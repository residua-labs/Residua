-- provenance: ours (searched: hyper/Closure.rsd, lib/Hyper.rsd, hyper/semiring.rsd)
-- hyper/Closure.rsd
-- Bootstrap. Not part of the trust base. closure_claim = 0.
--
-- `scan` walks the exported nodes with a breadth-first count and prints
-- the 20 roots this lane runs. `hyper` runs `Lib.Hyper.fixpoint` on
-- those roots. Neither path is the evalr walk. Predictions are written
-- from `scan`, before `hyper`.
import Hyper
import Lean.Data.Json
open Lean

structure Pin where
  q : String
  edges : Array String

structure Stat where
  q : String
  size : Nat
  dang : Nat
  apps : Nat
  layers : Nat

def loadPins (path : String) : IO (Array Pin) := do
  let text ← IO.FS.readFile path
  let j ← IO.ofExcept (Json.parse text)
  let arr ← IO.ofExcept j.getArr?
  let mut out : Array Pin := #[]
  for n in arr do
    let q ← IO.ofExcept ((n.getObjVal? "node_q").bind Json.getStr?)
    let ej ← IO.ofExcept (n.getObjVal? "edges")
    let xs ← IO.ofExcept ej.getArr?
    let mut ts : Array String := #[]
    for e in xs do
      let t ← IO.ofExcept ((e.getObjVal? "target_q").bind Json.getStr?)
      ts := ts.push t
    out := out.push { q, edges := ts }
  return out

def dropEdge (pins : Array Pin) (owner target : String) : Array Pin :=
  pins.map fun p =>
    if p.q != owner then p
    else
      Id.run do
        let mut ts : Array String := #[]
        let mut dropped := false
        for t in p.edges do
          if !dropped && t == target then dropped := true else ts := ts.push t
        { p with edges := ts }

/-- The scan is a query over `Lib.Hyper`, not a second store or walk.
    Boolean closure gives the reachable nodes; the `(min,+)` closure gives
    breadth-first depth. `apps` and `dang` are folds over the input pins
    partitioned by that closure. -/
def scanFuel : Int := 1000000000

def boolS : Lib.Hyper.Semiring Bool :=
  { zero := false, one := true, plus := fun a b => a || b, times := fun a b => a && b }

def sameB (a b : Bool) : Bool :=
  a == b

/-- This instance uses one kind. Identical q bytes under another kind would
    be a different node; the export does not do that. -/
def pinKind : String := "module"

def pq (q : String) : Lib.Hyper.NQ :=
  { kind := pinKind, q := q }

def edgeList {α : Type} (w : α) (pins : Array Pin) : List (Lib.Hyper.Edge α) :=
  pins.foldl (init := []) fun acc p =>
    p.edges.foldl (init := acc) fun acc t =>
      { head := pq t, prem := [pq p.q], w := w } :: acc

def hyperEdges (pins : Array Pin) : List (Lib.Hyper.Edge Bool) :=
  edgeList true pins

def minEdges (pins : Array Pin) : List (Lib.Hyper.Edge (Option Nat)) :=
  edgeList (some 1) pins

def mpPlus : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

def mpTimes : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a + b)
  | _, _ => none

def minS : Lib.Hyper.Semiring (Option Nat) :=
  { zero := none, one := some 0, plus := mpPlus, times := mpTimes }

def sameN (a b : Option Nat) : Bool :=
  a == b

def baseCell {α : Type} (root : Lib.Hyper.NQ) (w : α) : List (Lib.OrderedMap.KV (Lib.Hyper.Cell α)) :=
  [{ k := Lib.Hyper.nqKey root, v := { nq := root, w := w } }]

def isKnown (pins : Array Pin) (q : String) : Bool :=
  pins.foldl (fun acc p => acc || p.q == q) false

def trueQs (value : List (Lib.OrderedMap.KV (Lib.Hyper.Cell Bool))) : List String :=
  value.foldl (fun acc row => if row.v.w then row.v.nq.q :: acc else acc) []

def depthAt (value : List (Lib.OrderedMap.KV (Lib.Hyper.Cell (Option Nat)))) (q : String) : Option Nat :=
  match value.find? (fun row => row.v.nq.q == q) with
  | some row => row.v.w
  | none => none

/-- Reachability, dangling count and edge applications are read from the
    Boolean closure. `layers` is the maximum shortest depth plus one, read
    from the `(min,+)` closure of the same graph. A refusal is represented
    as zero rows so it cannot silently pass the scan's exact-output check. -/
def pinStat (bm : Lib.Hyper.Mem Bool) (mm : Lib.Hyper.Mem (Option Nat)) (pins : Array Pin) (root : String) : Stat :=
  let rq := pq root
  match Lib.Hyper.fixpoint sameB boolS true bm (baseCell rq true) (Lib.Hyper.Start.roots [rq]) scanFuel,
        Lib.Hyper.fixpoint sameN minS true mm (baseCell rq (some 0)) (Lib.Hyper.Start.roots [rq]) scanFuel with
  | Lib.Hyper.Ans.ok rb, Lib.Hyper.Ans.ok rm =>
    let qs := trueQs rb.value
    let size := qs.length
    let dang := qs.foldl (fun acc q => if isKnown pins q then acc else acc + 1) 0
    let apps := pins.foldl (fun acc p => if qs.any (· == p.q) then acc + p.edges.size else acc) 0
    let maxDepth := rm.value.foldl (fun acc row =>
      match row.v.w with
      | some d => max acc d
      | none => acc) 0
    let edgeLayers := pins.foldl (fun acc p =>
      if p.edges.size == 0 || !(qs.any (· == p.q)) then acc
      else
        match depthAt rm.value p.q with
        | some d => max acc (d + 2)
        | none => acc) 0
    { q := root, size, dang, apps, layers := max (maxDepth + 1) edgeLayers }
  | _, _ =>
    { q := root, size := 0, dang := 0, apps := 0, layers := 0 }

def countOf (counts : List (String × Nat)) (a : String) : Nat :=
  match counts.find? (fun p => p.1 == a) with
  | some p => p.2
  | none => 0

def bumpCount (counts : List (String × Nat)) (a : String) : List (String × Nat) :=
  if counts.any (fun p => p.1 == a) then
    counts.map fun p => if p.1 == a then (p.1, p.2 + 1) else p
  else
    counts ++ [(a, 1)]

def showStat (s : Stat) : String :=
  s!"{s.q} size={s.size} dang={s.dang} apps={s.apps} layers={s.layers}"

def appOf (q : String) : String :=
  if q.startsWith "apps/" then (q.drop 5).takeWhile (fun c => c != '/') else q.takeWhile (fun c => c != '/')

def required : Array String := #[
  "apps/lts-faithful/lts.always.scm",
  "apps/crb-faithful/crb.modules.json",
  "apps/verified-computation-ledger/programs/codex1_to_record.modules.json",
  "conformance/lean_emitted/rcc/formal/induct_product_modules.json"
]

def wanted (s : Stat) : Bool :=
  s.size >= 2 && s.size <= 40 && s.dang == 0 && s.layers <= 64 && s.apps <= 80

partial def choose (bm : Lib.Hyper.Mem Bool) (mm : Lib.Hyper.Mem (Option Nat)) (pins : Array Pin) : Array Stat := Id.run do
  let mut out : Array Stat := #[]
  let mut seen : List String := []
  let mut perApp : List (String × Nat) := []
  for q in required do
    let s := pinStat bm mm pins q
    out := out.push s
    seen := q :: seen
    let a := appOf q
    perApp := bumpCount perApp a
  let ps := pins.qsort (fun a b => a.q < b.q)
  for p in ps do
    let q := p.q
    if out.size >= 20 then
      pure ()
    else if seen.any (· == q) then
      pure ()
    else if p.edges.size > 6 then
      pure ()
    else if countOf perApp (appOf q) >= 2 then
      pure ()
    else
      let s := pinStat bm mm pins q
      if wanted s then
        out := out.push s
        seen := q :: seen
        perApp := bumpCount perApp (appOf q)
  out

def showKeys (ks : List String) : String :=
  String.intercalate "," ks

def seenOf (pins : Array Pin) (value : List (Lib.OrderedMap.KV (Lib.Hyper.Cell Bool))) : String × String × Nat × Nat :=
  -- `value` is sorted by `nqKey`. Kind is the constant `pinKind`, so q order
  -- is the sorted order. A false weight is not seen.
  Id.run do
    let mut seen : Array String := #[]
    let mut dang : Array String := #[]
    for row in value do
      if row.v.w then
        let q := row.v.nq.q
        seen := seen.push q
        if !isKnown pins q then dang := dang.push q
    (showKeys seen.toList, showKeys dang.toList, seen.size, dang.size)

def runHyper (pins : Array Pin) (roots : Array Stat) (fuel : Int) : IO Unit := do
  let edges := hyperEdges pins
  let g := Lib.Hyper.build edges
  let m := Lib.Hyper.memOf g
  for r in roots do
    let t0 ← IO.monoMsNow
    let root := pq r.q
    let base : List (Lib.OrderedMap.KV (Lib.Hyper.Cell Bool)) :=
      [{ k := Lib.Hyper.nqKey root, v := { nq := root, w := true } }]
    match Lib.Hyper.fixpoint sameB boolS true m base (Lib.Hyper.Start.roots [root]) fuel with
    | Lib.Hyper.Ans.refuse name p =>
      let t1 ← IO.monoMsNow
      IO.println s!"HYPER {r.q} refuse={name} applied={p.applied} ms={t1 - t0}"
    | Lib.Hyper.Ans.ok p =>
      let (seen, dang, sn, dn) := seenOf pins p.value
      let t1 ← IO.monoMsNow
      IO.println s!"HYPER {r.q} size={sn} dangN={dn} applied={p.applied} ms={t1 - t0} seen={seen} dang={dang}"

def main (args : List String) : IO Unit := do
  match args with
  | ["scan", pinsPath] =>
    let pins ← loadPins pinsPath
    let bm := Lib.Hyper.memOf (Lib.Hyper.build (hyperEdges pins))
    let mm := Lib.Hyper.memOf (Lib.Hyper.build (minEdges pins))
    let rows := choose bm mm pins
    IO.println s!"roots={rows.size} nodes={pins.size}"
    let mut maxApps := 0
    let mut maxSize := 0
    let mut maxLayers := 0
    let mut maxQ := ""
    for r in rows do
      IO.println (showStat r)
      if r.apps > maxApps then
        maxApps := r.apps
        maxQ := r.q
      if r.size > maxSize then maxSize := r.size
      if r.layers > maxLayers then maxLayers := r.layers
    let fuel := max maxApps (max maxLayers 1)
    IO.println s!"largest_apps={maxApps} at={maxQ} largest_size={maxSize} largest_layers={maxLayers} fuel={fuel}"
    IO.println "scan; closure_claim = 0"
  | ["hyper", pinsPath, fuelS] =>
    let pins ← loadPins pinsPath
    let bm := Lib.Hyper.memOf (Lib.Hyper.build (hyperEdges pins))
    let mm := Lib.Hyper.memOf (Lib.Hyper.build (minEdges pins))
    let rows := choose bm mm pins
    let fuel := fuelS.toInt!
    runHyper pins rows fuel
    IO.println "hyper run; closure_claim = 0"
  | ["mutant", pinsPath, fuelS, owner, target, root] =>
    let pins := dropEdge (← loadPins pinsPath) owner target
    let bm := Lib.Hyper.memOf (Lib.Hyper.build (hyperEdges pins))
    let mm := Lib.Hyper.memOf (Lib.Hyper.build (minEdges pins))
    let rows : Array Stat := #[pinStat bm mm pins root]
    runHyper pins rows fuelS.toInt!
    IO.println "mutant; closure_claim = 0"
  | _ =>
    throw (IO.userError "usage: scan <pins> | hyper <pins> <fuel> | mutant <pins> <fuel> <owner> <target> <root>")
