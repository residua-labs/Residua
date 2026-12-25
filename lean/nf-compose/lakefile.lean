import Lake
open Lake DSL

package nfcompose where
  extraDepTargets := #[`pinSha, `compose0RuntimeSources, `rsdProductionSources,
    `compose0TrellisSources]

require «mstnf-primitives» from "../mstnf-primitives"

/- Pin check. The bytes are the contracts copy of MST-NF@4432a34
   MSTNecessityExecModelMWE.lean. sha256 is the digest in SOURCE_PIN.md. -/
target pinSha pkg : Unit := do
  let source := pkg.dir / "pinned" / "MSTNecessityExecModelMWE.lean"
  let digest ← IO.Process.output { cmd := "shasum", args := #["-a", "256", source.toString] }
  unless digest.exitCode == 0 do
    error s!"nfcompose_pin_sha_failed: {digest.stderr}"
  let expected := "3949bccb8b940250c130f4a1ee7dc16af237d46200fd90b9fb8607663ffb0758"
  unless digest.stdout.startsWith expected do
    error s!"nfcompose_pin_mismatch: {digest.stdout}"
  let closureSource := pkg.dir / "pinned" / "Closure.lean"
  let closureDigest ← IO.Process.output { cmd := "shasum", args := #["-a", "256", closureSource.toString] }
  unless closureDigest.exitCode == 0 &&
      closureDigest.stdout.startsWith "7f049cabc555b161f34b3a2da5f12721789326a09f5cabb24bbc366e5dd244d1" do
    error s!"nfcompose_closure_pin_mismatch: {closureDigest.stdout}"
  let semiringSource := pkg.dir / "pinned" / "Semiring.lean"
  let semiringDigest ← IO.Process.output { cmd := "shasum", args := #["-a", "256", semiringSource.toString] }
  unless semiringDigest.exitCode == 0 &&
      semiringDigest.stdout.startsWith "8b6c4b6f5754dc736bc2b0627e99317808f97a2505530d6f38ac97baa56b1e8e" do
    error s!"nfcompose_semiring_pin_mismatch: {semiringDigest.stdout}"
  return BuildJob.pure ()

/- Exact pinned runtime bytes for Compose0.RuntimeBinding's Lib.Hyper.check witness
   (same byte-exact OrderedMap.rsd and Hyper.rsd E11 as compose0/lakefile.lean,
   checked via sha256 without compose0's unrelated seal/rsd targets). -/
target compose0RuntimeSources pkg : Unit := do
  let dest := pkg.buildDir / "compose0-runtime-src"
  IO.FS.createDirAll dest
  for (name, expected) in #[
      ("OrderedMap", "92b18c786954d463b1b8309ccf2de58b231e63e7e9dc70bf9f3f7dd8afe29765"),
      ("Hyper", "f7cad30dae191a66b6366d9fc31c82f6ced5a92f2a2acac128b71a7edca1f50c")] do
    let source := pkg.dir / ".." / ".." / "lib" / (name ++ ".rsd")
    let digest ← IO.Process.output { cmd := "shasum", args := #["-a", "256", source.toString] }
    unless digest.exitCode == 0 && digest.stdout.startsWith expected do
      error s!"nfcompose_runtime_source_mismatch: {name}: {digest.stdout}"
    let bytes ← IO.FS.readBinFile source
    let outputFile := dest / (name ++ ".lean")
    let changed ← if ← outputFile.pathExists then do
        pure ((← IO.FS.readBinFile outputFile).data != bytes.data)
      else pure true
    if changed then IO.FS.writeBinFile outputFile bytes
  return BuildJob.pure ()

/- Compile Rsd scheduler modules from production RSD sources. The shared
   Lib modules come from mstnf-primitives, so its Store and hash constants
   have one identity for both proof packages. -/
target rsdProductionSources pkg : Unit := do
  let root := pkg.dir / ".." / ".."
  let dest := pkg.buildDir / "rsd-production-src"
  for (name, header, sources) in #[
      ("Rhizome/Store/Hex", "", #["hyper/rhizome/store/Hex.rsd"]),
      ("RsdSource/Schedule", "",
        #["lib/rsd/schedule.rsd", "lib/rsd/ScheduleLaws.rsd"]),
      ("RsdSource/Graph", "", #["lib/rsd/graph.rsd"]),
      ("RsdSource/Protocol",
        "import Lib.Sha256\nimport Lib.Rsd.Store\nimport Lib.Rsd.Codec\n",
        #["lib/Session.rsd", "lib/rsd/ninep.rsd", "lib/rsd/CommandDevice.rsd"]),
      ("RsdSource/Build",
        "import RsdSource.Protocol\nimport RsdSource.Graph\nimport RsdSource.Schedule\nimport Lib.Rsd.Keys\n",
        #["lib/rsd/BuildSession.rsd"]),
      ("RsdSource/CommandFixtures", "import RsdSource.Protocol\n",
        #["lib/rsd/CommandDeviceRows.rsd"]),
      ("RsdSource/BuildRows",
        "import Lean\nimport RsdSource.Build\nimport RsdSource.CommandFixtures\n",
        #["lib/rsd/BuildSessionRows.rsd"]) ] do
    let outputFile := dest / (name ++ ".lean")
    IO.FS.createDirAll outputFile.parent.get!
    -- A pasted source may carry its own imports (lib/rsd/ninep.rsd imports Rhizome.Store.Hex since
    -- 2026-12-08). Lean takes imports only at the top of a file, so they move above the pasted bodies;
    -- a source without imports is pasted byte for byte as before.
    let headerLines := header.splitOn "\n"
    let mut hoisted : Array String := #[]
    let mut body := ByteArray.empty
    for source in sources do
      let text ← IO.FS.readFile (root / source)
      let lines := text.splitOn "\n"
      let imports := lines.filter (·.startsWith "import ")
      for line in imports do
        unless headerLines.contains line || hoisted.contains line do
          hoisted := hoisted.push line
      let kept := if imports.isEmpty then text
        else "\n".intercalate (lines.filter (fun l => !l.startsWith "import "))
      body := body ++ "\n".toUTF8 ++ kept.toUTF8
    let bytes := header.toUTF8 ++ (String.join (hoisted.toList.map (· ++ "\n"))).toUTF8 ++ body
    let changed ← if ← outputFile.pathExists then do
      pure ((← IO.FS.readBinFile outputFile).data != bytes.data)
    else pure true
    if changed then IO.FS.writeBinFile outputFile bytes
  return BuildJob.pure ()

lean_lib pinned where
  srcDir := "pinned"
  roots := #[`Closure, `Semiring]

/- Existing StepExecModel and the tagged-sum theorem. Read, not copied. -/
lean_lib algorithms where
  srcDir := "../hyper"
  roots := #[`algorithms.ResiduaRCCStepExecModel,
    `algorithms.ResiduaRCCFormalCore,
    `algorithms.ResiduaConfluxMSTNFComposition]

-- The same list as in lean/mstnf-primitives: in a workspace of several packages the first one that has a module builds it,
-- and Lean takes the first folder of its path that has the first component of a name, so one package has the whole list.
lean_lib MSTNFPublishedHyper where
  srcDir := "../hyper"
  globs := #[.submodules `MSTNF.Layers.Hyper, .one `MSTNF.Layers.Boolean.BooleanTable,
    .one `MSTNF.Layers.Boolean.NamedCone, .one `MSTNF.Layers.Compat.FiniteArrayLaws]

lean_lib Round2 where
  srcDir := "../hyper"
  roots := #[`Round2.Iteration, `Round2.Hypergraph, `Round2.Delta,
    `Round2.DemandBatch, `Round2.Certificate, `Round2.Semiring,
    `Round2.FiniteHeight, `Round2.GeneralJoinTree, `Round2.HyperExamples,
    `Round2.BooleanSemiring, `Round2.Provenance, `Round2.MSTNF,
    `Round2.AdmissionGraph,
    `Round2.RCCBridge, `Round2.MSTNFWitnesses, `Round2.Authority,
    `Round2.Schedule]

/- The shared Layer 2 union and view laws are imported as source, so the
   carrier can reduce directly to the same algebra rather than copy it. -/
lean_lib Layer2Source where
  srcDir := "../mstnf-boolean"
  roots := #[`Layer2, `Layer2Union, `WeightedView,
    `BooleanTable, `ComponentSolve, `WeightedChecked, `ProvenanceChecked]

lean_lib FiniteArraySource where
  srcDir := "../mstnf-boolean/compat414"
  roots := #[`FiniteArrayLaws]

/- Reuse the layer owner's row checker and typed cases when an adopting
   project selects the full witnessed GraphLayer carrier. -/
lean_lib AdoptionSource where
  srcDir := "../mstnf-boolean"
  roots := #[`AdoptionCheck, `AdoptionCore]

lean_lib incrSlice where
  srcDir := "../../quench/lean"
  roots := #[`incr.Engine, `incr.ImageScoped, `incr.Bind, `incr.Defunctionalized,
    `incr.Flat, `incr.RefinementClosure, `incr.AbstractConsumer,
    `incr.AbstractFixtures, `incr.Bounded, `incr.CarrierFixtures,
    `incr.BoundedFixtures, `rcic.ScmEvalFuelMono, `Residua.SlotSemanticsCore,
    `Quench.SHA256]

lean_lib Compose0PinnedRuntime where
  srcDir := ".lake/build/compose0-runtime-src"
  roots := #[`OrderedMap, `Hyper]

lean_lib ProductionRsd where
  srcDir := ".lake/build/rsd-production-src"
  roots := #[`Rhizome.Store.Hex, `RsdSource.Schedule, `RsdSource.Graph, `RsdSource.Protocol,
    `RsdSource.Build, `RsdSource.CommandFixtures]

lean_exe nfcompose_rsd_build_rows where
  srcDir := ".lake/build/rsd-production-src"
  root := `RsdSource.BuildRows

lean_lib ProductionQFormat where
  srcDir := "../../semantics"
  roots := #[`NF.QFormat]

lean_lib QFormatSectionSource where
  srcDir := "../mstnf-primitives"
  roots := #[`QFormatLaws, `QFormatScalar, `QFormatType,
    `QFormatValue, `QFormatSection]

target compose0TrellisSources pkg : Unit := do
  proc {
    cmd := (← getLake).toString
    args := #["build", "rsdSources"]
    cwd := some (pkg.dir / "../compose0")
  }
  return BuildJob.pure ()

/- The shared graph carrier reads the bundle generated by compose0. -/
lean_lib RsdPinnedSource where
  srcDir := "../compose0/.lake/build/rsd-src"
  roots := #[`RsdPinned]

lean_lib Compose0Slice where
  srcDir := "../compose0"
  moreLeanArgs := #["-DmaxRecDepth=2048"]
  roots := #[`Compose0.Boundary, `Compose0.Network, `Compose0.Specialization,
    `Compose0.Relations, `Compose0.CheckerNF, `Compose0.Semantics,
    `Compose0.Locality, `Compose0.Acceptance, `Compose0.RuntimeProbe,
    `Compose0.RuntimeBinding, `Compose0.RuntimeAcceptance]

lean_lib axiomTiers where
  srcDir := "../axiom-tiers"
  roots := #[`AxiomTiers]

@[default_target]
lean_lib NfCompose where
  roots := #[`NfCompose.Basic, `NfCompose.GraphLayer, `NfCompose.GraphLayerSemiring,
    `NfCompose.GraphLayerComponent, `NfCompose.GraphLayerCheckedWeighted,
    `NfCompose.GraphLayerProvenance,
    `NfCompose.GraphLayerAdoption,
    `NfCompose.GraphQBinding, `NfCompose.GraphLayerStore, `NfCompose.GraphLayerRep,
    `NfCompose.GraphLayerOutputRead, `NfCompose.RsdBuildSessionBridge,
    `NfCompose.GraphLayerPublish, `NfCompose.GraphLayerQFormat,
    `NfCompose.Bridge, `NfCompose.Capabilities,
    `NfCompose.IncrEntry, `NfCompose.Compose0Entry, `NfCompose.RccEntry,
    `NfCompose.Sum,
    `NfCompose.Seq, `NfCompose.Prod, `NfCompose.AtMostOne,
    `NfCompose.Dispatch, `NfCompose.Hop, `NfCompose.Rec,
    `NfCompose.HopCompose, `NfCompose.RelationalHop, `NfCompose.Observation,
    `NfCompose.ForwardBackward, `NfCompose.RuntimeRefinement,
    `NfCompose.HyperRefinement, `NfCompose.WeightedExecBridge, `NfCompose.WeightedRunBridge,
    `NfCompose.WeightedFuelBound, `NfCompose.WeightedLeastBound,
    `NfCompose.WeightedGuardBound,
    `NfCompose.WeightedTerminalBound,
    `NfCompose.HyperBoolBridge,
    `NfCompose.HyperBoolQueueBudget,
    `NfCompose.HyperBoolBatchBudget,
    `NfCompose.HyperBoolGuardReserve,
    `NfCompose.HyperBoolLoopBudget,
    `NfCompose.HyperBoolGraphBudget,
    `NfCompose.HyperBoolSemiringBudget,
    `NfCompose.HyperBoolSemiringCounterexample,
    `NfCompose.HyperBoolSemiringProductionFuel,
    `NfCompose.HyperBoolSemiringCachedBridge,
    `NfCompose.HyperBoolSemiringWake,
    `NfCompose.HyperDemandWeakening,
    `NfCompose.ObservationHop, `NfCompose.ObservationRuntime, `NfCompose.Round1Axioms,
    `NfCompose.IndexedRun, `NfCompose.NamedPassage, `NfCompose.IndexedRelationalHop,
    `NfCompose.ModelRunPassage, `NfCompose.IndexedW5Shape, `NfCompose.IndexedLegacy,
    `NfCompose.TrustBoundary, `NfCompose.Round2Axioms]

/-- The two lists of what the theorems rest on, printed when they are compiled. -/
lean_lib AxiomLists where
  roots := #[`NfCompose.Axioms, `NfCompose.Layer0Axioms]

lean_lib CheckedStatus where
  roots := #[`NfRec.CheckedStatus]

lean_lib WeightedOwnRowsAudit where
  roots := #[`NfCompose.WeightedOwnRows]
