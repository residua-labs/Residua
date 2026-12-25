-- provenance: ours (searched: lib/Hyper.rsd, lib/OrderedMap.rsd, lean/hyper/Round2/Hypergraph.lean, lean/hyper/Round2/Delta.lean)
import Hyper
import Semiring
import Round2.Hypergraph
import Round2.Schedule
import Init.Data.String.Lemmas
import Init.Data.List.Lemmas
import Init.Data.UInt.Lemmas

namespace List

variable {α : Type u} {p : α → Bool} {xs : List α} {ls : List (List α)}

/-- Ported from Lean core/Mathlib `Init/Data/List/SplitOn/Lemmas.lean`,
    declaration `List.splitOnPPrepend_ne_nil`. -/
theorem splitOnPPrepend_ne_nil (p : α → Bool) (xs acc : List α) :
    splitOnPPrepend p xs acc ≠ [] := by
  induction xs generalizing acc with
  | nil =>
      rw [splitOnPPrepend.eq_1]
      exact List.noConfusion
  | cons x xs ih =>
      rw [splitOnPPrepend.eq_2]
      by_cases hx : p x = true
      · rw [if_pos hx]
        exact List.noConfusion
      · rw [if_neg hx]
        exact ih (x :: acc)

/-- Ported from Lean core/Mathlib `Init/Data/List/SplitOn/Lemmas.lean`,
    declaration `List.splitOnPPrepend_nil`. -/
@[simp] theorem splitOnPPrepend_nil {acc : List α} :
    splitOnPPrepend p [] acc = [acc.reverse] := rfl

/-- Ported from Lean core/Mathlib `Init/Data/List/SplitOn/Lemmas.lean`,
    declaration `List.splitOnPPrepend_nil_right`. -/
theorem splitOnPPrepend_nil_right :
    splitOnPPrepend p xs [] = splitOnP p xs := rfl

/-- Ported from Lean core/Mathlib `Init/Data/List/SplitOn/Lemmas.lean`,
    declaration `List.splitOnP_eq_splitOnPPrepend`. -/
theorem splitOnP_eq_splitOnPPrepend : splitOnP p xs = splitOnPPrepend p xs [] := rfl

/-- Ported from Lean core/Mathlib `Init/Data/List/SplitOn/Lemmas.lean`,
    declaration `List.splitOnPPrepend_cons_eq_ite`. -/
theorem splitOnPPrepend_cons_eq_ite {x : α} {xs acc : List α} :
    splitOnPPrepend p (x :: xs) acc =
      if p x then acc.reverse :: splitOnP p xs else splitOnPPrepend p xs (x :: acc) := by
  rw [splitOnPPrepend.eq_2]
  rfl

/-- Ported from Lean core/Mathlib `Init/Data/List/SplitOn/Lemmas.lean`,
    declaration `List.splitOnPPrepend_cons_pos`. -/
theorem splitOnPPrepend_cons_pos {p : α → Bool} {a : α} {l acc : List α} (h : p a) :
    splitOnPPrepend p (a :: l) acc = acc.reverse :: splitOnP p l := by
  simp [splitOnPPrepend_cons_eq_ite, h]

/-- Ported from Lean core/Mathlib `Init/Data/List/SplitOn/Lemmas.lean`,
    declaration `List.splitOnPPrepend_cons_neg`. -/
theorem splitOnPPrepend_cons_neg {p : α → Bool} {a : α} {l acc : List α} (h : p a = false) :
    splitOnPPrepend p (a :: l) acc = splitOnPPrepend p l (a :: acc) := by
  simp [splitOnPPrepend_cons_eq_ite, h]

/-- Ported from Lean core/Mathlib `Init/Data/List/SplitOn/Lemmas.lean`,
    declaration `List.splitOnP_cons_eq_ite_splitOnPPrepend`. -/
theorem splitOnP_cons_eq_ite_splitOnPPrepend {x : α} {xs : List α} :
    splitOnP p (x :: xs) = if p x then [] :: splitOnP p xs else splitOnPPrepend p xs [x] := by
  simp [splitOnPPrepend_cons_eq_ite, ← splitOnPPrepend_nil_right]

/-- Ported from Lean core/Mathlib `Init/Data/List/SplitOn/Lemmas.lean`,
    declaration `List.splitOnPPrepend_eq_modifyHead`. -/
theorem splitOnPPrepend_eq_modifyHead {xs acc : List α} :
    splitOnPPrepend p xs acc = modifyHead (acc.reverse ++ ·) (splitOnP p xs) := by
  induction xs generalizing acc with
  | nil =>
      rw [splitOnP_eq_splitOnPPrepend, splitOnPPrepend.eq_1]
      simp
  | cons hd tl ih =>
    simp [splitOnPPrepend_cons_eq_ite, splitOnP_cons_eq_ite_splitOnPPrepend, ih]
    split <;> simp <;> congr

/-- Ported from Lean core/Mathlib `Init/Data/List/SplitOn/Lemmas.lean`,
    declaration `List.splitOnP_ne_nil`. -/
theorem splitOnP_ne_nil (p : α → Bool) (xs : List α) : xs.splitOnP p ≠ [] :=
  splitOnPPrepend_ne_nil p xs []

/-- Ported from Lean core/Mathlib `Init/Data/List/SplitOn/Lemmas.lean`,
    declaration `List.splitOnP_cons_eq_ite_modifyHead`. -/
theorem splitOnP_cons_eq_ite_modifyHead (x : α) (xs : List α) :
    (x :: xs).splitOnP p =
      if p x then [] :: xs.splitOnP p else (xs.splitOnP p).modifyHead (cons x) := by
  simp [splitOnP_cons_eq_ite_splitOnPPrepend, splitOnPPrepend_eq_modifyHead]


/-- Ported from Lean core/Mathlib `Init/Data/List/Lemmas.lean`,
    declaration `List.intercalate_singleton`. -/
@[simp]
theorem intercalate_singleton {ys xs : List α} : ys.intercalate [xs] = xs := by
  simp [intercalate]

/-- Ported from Lean core/Mathlib `Init/Data/List/Lemmas.lean`,
    declaration `List.intercalate_cons_cons`. -/
@[simp]
theorem intercalate_cons_cons {ys l l' : List α} {zs : List (List α)} :
    ys.intercalate (l :: l' :: zs) = l ++ ys ++ ys.intercalate (l' :: zs) := by
  simp [intercalate]

/-- Ported from Lean core/Mathlib `Init/Data/List/Lemmas.lean`,
    declaration `List.intercalate_cons_cons_left`. -/
@[simp]
theorem intercalate_cons_cons_left {ys l : List α} {x : α} {zs : List (List α)} :
    ys.intercalate ((x :: l) :: zs) = x :: ys.intercalate (l :: zs) := by
  cases zs <;> simp

/-- Ported from Lean core/Mathlib `Init/Data/List/Lemmas.lean`,
    declaration `List.intercalate_cons_of_ne_nil`. -/
theorem intercalate_cons_of_ne_nil {ys l : List α} {zs : List (List α)} (h : zs ≠ []) :
    ys.intercalate (l :: zs) = l ++ ys ++ ys.intercalate zs :=
  match zs, h with
  | l'::zs, _ => by simp

/-- Ported from Lean core/Mathlib `Init/Data/List/SplitOn/Lemmas.lean`,
    declaration `List.splitOnP_eq_singleton`. -/
theorem splitOnP_eq_singleton (h : ∀ x ∈ xs, p x = false) : xs.splitOnP p = [xs] := by
  induction xs with
  | nil => simp [splitOnP]
  | cons hd tl ih =>
    simp only [mem_cons, forall_eq_or_imp] at h
    simp [splitOnP_cons_eq_ite_modifyHead, h.1, ih h.2]

/-- Ported from Lean core/Mathlib `Init/Data/List/SplitOn/Lemmas.lean`,
    declaration `List.splitOnP_append_cons`. -/
theorem splitOnP_append_cons (xs as : List α) {sep : α} (hsep : p sep) :
    (xs ++ sep :: as).splitOnP p = List.splitOnP p xs ++ List.splitOnP p as := by
  induction xs with
  | nil =>
      rw [List.nil_append, splitOnP_cons_eq_ite_modifyHead, if_pos hsep]
      simp [splitOnP]
  | cons hd tl ih =>
    obtain ⟨hd1, tl1, h1'⟩ := List.exists_cons_of_ne_nil (List.splitOnP_ne_nil (p := p) (xs := tl))
    by_cases hPh : p hd <;> simp [splitOnP_cons_eq_ite_modifyHead, *]

/-- Ported from Lean core/Mathlib `Init/Data/List/SplitOn/Lemmas.lean`,
    declaration `List.splitOnP_append_cons_of_forall_mem`. -/
theorem splitOnP_append_cons_of_forall_mem (h : ∀ x ∈ xs, p x = false) (sep : α)
    (hsep : p sep = true) (as : List α) : (xs ++ sep :: as).splitOnP p = xs :: as.splitOnP p := by
  rw [splitOnP_append_cons xs as hsep, splitOnP_eq_singleton h, singleton_append]

/-- Ported from Lean core/Mathlib `Init/Data/List/SplitOn/Lemmas.lean`,
    declaration `List.splitOn_eq_splitOnP`. -/
theorem splitOn_eq_splitOnP [BEq α] {x : α} {xs : List α} : xs.splitOn x = xs.splitOnP (· == x) :=
  rfl

/-- Ported from Lean core/Mathlib `Init/Data/List/SplitOn/Lemmas.lean`,
    declaration `List.splitOn_ne_nil`. -/
theorem splitOn_ne_nil [BEq α] (a : α) (xs : List α) : xs.splitOn a ≠ [] := by
  simp [splitOn_eq_splitOnP, splitOnP_ne_nil]

/-- Ported from Lean core/Mathlib `Init/Data/List/SplitOn/Lemmas.lean`,
    declaration `List.splitOn_cons_eq_ite_modifyHead`. -/
theorem splitOn_cons_eq_ite_modifyHead [BEq α] {a : α} (x : α) (xs : List α) :
    (x :: xs).splitOn a =
      if x == a then [] :: xs.splitOn a else (xs.splitOn a).modifyHead (cons x) := by
  simpa [splitOn_eq_splitOnP] using splitOnP_cons_eq_ite_modifyHead (p := (· == a)) x xs

/-- Ported from Lean core/Mathlib `Init/Data/List/SplitOn/Lemmas.lean`,
    declaration `List.splitOn_eq_singleton_of_beq_eq_false`. -/
theorem splitOn_eq_singleton_of_beq_eq_false [BEq α] {a : α} (h : ∀ x ∈ xs, (x == a) = false) :
    xs.splitOn a = [xs] := by
  simpa [splitOn_eq_splitOnP] using splitOnP_eq_singleton (p := (· == a)) h

/-- Ported from Lean core/Mathlib `Init/Data/List/SplitOn/Lemmas.lean`,
    declaration `List.splitOn_eq_singleton`. -/
theorem splitOn_eq_singleton [BEq α] [LawfulBEq α] {a : α} (h : a ∉ xs) :
    xs.splitOn a = [xs] :=
  splitOn_eq_singleton_of_beq_eq_false
    (fun _ hb => beq_eq_false_iff_ne.2 (fun hab => absurd hb (hab ▸ h)))

/-- Ported from Lean core/Mathlib `Init/Data/List/SplitOn/Lemmas.lean`,
    declaration `List.splitOn_append_cons_of_beq`. -/
theorem splitOn_append_cons_of_beq [BEq α] {a : α} (xs as : List α) {sep : α} (hsep : sep == a) :
    (xs ++ sep :: as).splitOn a = List.splitOn a xs ++ List.splitOn a as := by
  simpa [splitOn_eq_splitOnP] using splitOnP_append_cons (p := (· == a)) _ _ hsep

/-- Ported from Lean core/Mathlib `Init/Data/List/SplitOn/Lemmas.lean`,
    declaration `List.splitOn_append_cons_self`. -/
theorem splitOn_append_cons_self [BEq α] [ReflBEq α] {a : α} (xs as : List α) :
    (xs ++ a :: as).splitOn a = List.splitOn a xs ++ List.splitOn a as :=
  splitOn_append_cons_of_beq _ _ (by simp)

/-- Ported from Lean core/Mathlib `Init/Data/List/SplitOn/Lemmas.lean`,
    declaration `List.splitOn_append_cons_of_forall_mem_beq_eq_false`. -/
theorem splitOn_append_cons_of_forall_mem_beq_eq_false [BEq α] {a : α}
    (h : ∀ x ∈ xs, (x == a) = false) (sep : α)
    (hsep : sep == a) (as : List α) : (xs ++ sep :: as).splitOn a = xs :: as.splitOn a := by
  simpa [splitOn_eq_splitOnP] using splitOnP_append_cons_of_forall_mem (p := (· == a)) h _ hsep _

/-- Ported from Lean core/Mathlib `Init/Data/List/SplitOn/Lemmas.lean`,
    declaration `List.splitOn_append_cons_self_of_not_mem`. -/
theorem splitOn_append_cons_self_of_not_mem [BEq α] [LawfulBEq α] {a : α}
    (h : a ∉ xs) (as : List α) : (xs ++ a :: as).splitOn a = xs :: as.splitOn a :=
  splitOn_append_cons_of_forall_mem_beq_eq_false
    (fun b hb => beq_eq_false_iff_ne.2 fun hab => absurd hb (hab ▸ h)) _ (by simp) _


/-- Local list lemma: `modifyHead` preserves the tail. -/
theorem tail_modifyHead' {f : α → α} {l : List α} :
    (l.modifyHead f).tail = l.tail := by
  cases l <;> rfl

/-- If the separator occurs in the input, splitting produces at least two pieces. -/
theorem splitOn_tail_ne_nil_of_mem [BEq α] [LawfulBEq α] {a : α} {xs : List α} (h : a ∈ xs) :
    (xs.splitOn a).tail ≠ [] := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [splitOn_cons_eq_ite_modifyHead]
    cases hbeq : x == a with
    | false =>
      have hx : x ≠ a := beq_eq_false_iff_ne.mp hbeq
      have htailmem : a ∈ xs := by
        rcases List.mem_cons.mp h with hxa | hrest
        · exact False.elim (hx hxa.symm)
        · exact hrest
      rw [if_neg (fun h => Bool.noConfusion h), tail_modifyHead']
      exact ih htailmem
    | true =>
      have hx : x = a := beq_iff_eq.mp hbeq
      subst x
      rw [if_pos rfl]
      exact splitOn_ne_nil a xs

/-- Ported from Lean core/Mathlib `Init/Data/List/SplitOn/Lemmas.lean`,
    declaration `List.intercalate_splitOn`. -/
@[simp]
theorem intercalate_splitOn [BEq α] [LawfulBEq α] (x : α) : [x].intercalate (xs.splitOn x) = xs := by
  induction xs with
  | nil => simp [splitOn, splitOnP, splitOnPPrepend, intercalate]
  | cons hd tl ih =>
    simp only [splitOn_cons_eq_ite_modifyHead, beq_iff_eq]
    split
    · simp_all [intercalate_cons_of_ne_nil, splitOn_ne_nil]
    · have hsp := splitOn_ne_nil x tl
      generalize splitOn x tl = ls at *
      cases ls <;> simp_all

/-- Ported from Lean core/Mathlib `Init/Data/List/SplitOn/Lemmas.lean`,
    declaration `List.splitOn_intercalate`. -/
theorem splitOn_intercalate [BEq α] [LawfulBEq α] (x : α) (hx : ∀ l ∈ ls, x ∉ l) (hls : ls ≠ []) :
    ([x].intercalate ls).splitOn x = ls := by
  induction ls with
  | nil => simp at hls
  | cons hd tl ih =>
    simp only [mem_cons, forall_eq_or_imp] at hx
    match tl with
    | [] => simpa using splitOn_eq_singleton hx.1
    | t::tl =>
      simp only [intercalate_cons_cons, append_assoc, cons_append, nil_append]
      rw [splitOn_append_cons_self_of_not_mem hx.1, ih hx.2 (by simp)]


/-- Local correctness layer: reversing a nodup list preserves nodup. -/
theorem nodup_reverse_of_nodup {α : Type} (xs : List α) (h : xs.Nodup) : xs.reverse.Nodup := by
  unfold List.Nodup
  rw [List.pairwise_reverse]
  exact List.Pairwise.imp (fun hne => hne.symm) h

/-- Local correctness layer for core `eraseDups.loop`: membership is exactly
accumulator membership or input membership. -/
theorem mem_eraseDups_loop {α : Type} [BEq α] [LawfulBEq α] (x : α) :
    ∀ (ys acc : List α), x ∈ eraseDups.loop ys acc ↔ x ∈ acc ∨ x ∈ ys
  | [], acc => by
      rw [eraseDups.loop.eq_1, mem_reverse]
      simp
  | y :: ys, acc => by
      rw [eraseDups.loop.eq_2]
      cases helem : List.elem y acc with
      | true =>
          rw [mem_eraseDups_loop x ys acc]
          have hyacc : y ∈ acc := by
            have hm := elem_eq_mem y acc
            rw [helem] at hm
            exact of_decide_eq_true hm.symm
          constructor
          · intro h
            rcases h with hacc | hys
            · exact Or.inl hacc
            · exact Or.inr (mem_cons_of_mem y hys)
          · intro h
            rcases h with hacc | hyys
            · exact Or.inl hacc
            · rcases mem_cons.mp hyys with hyeq | hys
              · subst y
                exact Or.inl hyacc
              · exact Or.inr hys
      | false =>
          rw [mem_eraseDups_loop x ys (y :: acc)]
          constructor
          · intro h
            rcases h with haccy | hys
            · rcases mem_cons.mp haccy with hxy | hacc
              · subst y
                exact Or.inr (mem_cons_self x ys)
              · exact Or.inl hacc
            · exact Or.inr (mem_cons_of_mem y hys)
          · intro h
            rcases h with hacc | hyys
            · exact Or.inl (mem_cons_of_mem y hacc)
            · rcases mem_cons.mp hyys with hyeq | hys
              · subst y
                exact Or.inl (mem_cons_self x acc)
              · exact Or.inr hys

/-- Local correctness layer: `eraseDups` preserves membership. -/
theorem mem_eraseDups {α : Type} [BEq α] [LawfulBEq α] (x : α) (xs : List α) :
    x ∈ xs.eraseDups ↔ x ∈ xs := by
  unfold eraseDups
  rw [mem_eraseDups_loop x xs []]
  simp

/-- Local correctness layer: the loop invariant for nodup of `eraseDups`. -/
theorem nodup_eraseDups_loop {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (ys acc : List α), acc.Nodup → (eraseDups.loop ys acc).Nodup
  | [], acc, hacc => by
      rw [eraseDups.loop.eq_1]
      exact nodup_reverse_of_nodup acc hacc
  | y :: ys, acc, hacc => by
      rw [eraseDups.loop.eq_2]
      cases helem : List.elem y acc with
      | true =>
          exact nodup_eraseDups_loop ys acc hacc
      | false =>
          have hyacc : y ∉ acc := by
            intro hymem
            have hm := elem_eq_mem y acc
            have hdec : decide (y ∈ acc) = true := decide_eq_true hymem
            rw [← hm] at hdec
            rw [helem] at hdec
            exact Bool.noConfusion hdec
          have hacc1 : (y :: acc).Nodup := by
            rw [List.nodup_cons]
            exact ⟨hyacc, hacc⟩
          exact nodup_eraseDups_loop ys (y :: acc) hacc1

/-- Local correctness layer: `eraseDups` produces a nodup list. -/
theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] (xs : List α) : xs.eraseDups.Nodup := by
  unfold eraseDups
  apply nodup_eraseDups_loop
  exact List.Pairwise.nil

end List


/-!
Refinement of the executable Boolean `Lib.Hyper.fixpoint` into the proved
Round2 least-fixed-point hypergraph semantics.

The census maps executable string keys to the finite Round2 node type.  The
proof below is intentionally about the executable worklist, not about a
re-stated naive algorithm.
-/

namespace NfCompose.HyperRefinement

open Lib.OrderedMap
open Lib.Hyper
open Round2
open Round2.Hypergraph


theorem char_eq_of_not_lt (a b : Char) (hab : ¬ a < b) (hba : ¬ b < a) : a = b := by
  have hba_le : b ≤ a := Char.not_lt.mp hab
  have hab_le : a ≤ b := Char.not_lt.mp hba
  have hbv : a.val.toBitVec = b.val.toBitVec := by
    apply BitVec.le_antisymm
    · exact hab_le
    · exact hba_le
  have hv : a.val = b.val := UInt32.eq_of_toBitVec_eq hbv
  cases a
  cases b
  cases hv
  rfl

theorem char_list_trichotomy : ∀ xs ys : List Char, xs < ys ∨ xs = ys ∨ ys < xs
  | [], [] => Or.inr (Or.inl rfl)
  | [], y :: ys => Or.inl (List.lt.nil y ys)
  | x :: xs, [] => Or.inr (Or.inr (List.lt.nil x xs))
  | x :: xs, y :: ys => by
      by_cases hxy : x < y
      · exact Or.inl (List.lt.head xs ys hxy)
      · by_cases hyx : y < x
        · exact Or.inr (Or.inr (List.lt.head ys xs hyx))
        · have xeq : x = y := char_eq_of_not_lt x y hxy hyx
          subst y
          rcases char_list_trichotomy xs ys with ht | heq | ht
          · exact Or.inl (List.lt.tail hxy hyx ht)
          · exact Or.inr (Or.inl (by rw [heq]))
          · exact Or.inr (Or.inr (List.lt.tail hyx hxy ht))

theorem string_eq_of_data : ∀ {a b : String}, a.data = b.data → a = b
  | ⟨_⟩, ⟨_⟩, rfl => rfl

theorem string_lt_trichotomy (a b : String) : a < b ∨ a = b ∨ b < a := by
  rcases char_list_trichotomy a.data b.data with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (string_eq_of_data h))
  · exact Or.inr (Or.inr h)

theorem string_lt_trans {a b c : String} : a < b → b < c → a < c := by
  change a.data < b.data → b.data < c.data → a.data < c.data
  intro h1 h2
  exact List.lt_trans Char.lt_trans (by
    intro x y z hyx hzy
    have hyx_le : y ≤ x := Char.not_lt.mp hyx
    have hzy_le : z ≤ y := Char.not_lt.mp hzy
    have hzx_le : z ≤ x := UInt32.le_trans hzy_le hyx_le
    exact Char.not_lt.mpr hzx_le) h1 h2

theorem string_lt_asymm {a b : String} (h : a < b) : ¬ b < a := by
  intro hba
  exact String.lt_irrefl a (string_lt_trans h hba)

theorem string_lt_of_ne_not_gt {a b : String} (hne : a ≠ b) (hgt : ¬ b < a) : a < b := by
  rcases string_lt_trichotomy a b with h | h | h
  · exact h
  · exact False.elim (hne h)
  · exact False.elim (hgt h)

def insertKV {α : Type} (k : String) (v : α) : List (KV α) → List (KV α)
  | [] => [{ k := k, v := v }]
  | x :: xs =>
    if x.k == k then { k := k, v := v } :: xs
    else if k < x.k then { k := k, v := v } :: x :: xs
    else x :: insertKV k v xs

theorem putV_go_eq_insertKV {α : Type} (k : String) (v : α) :
    ∀ (rest acc : List (KV α)),
      putV.go k v acc rest = revAppend acc (insertKV k v rest)
  | [], acc => by simp [putV.go, insertKV]
  | x :: xs, acc => by
      by_cases heq : x.k == k
      · simp [putV.go, insertKV, heq]
      · by_cases hlt : k < x.k
        · simp [putV.go, insertKV, heq, hlt]
        · have ih := putV_go_eq_insertKV k v xs (x :: acc)
          simp [putV.go, insertKV, heq, hlt]
          exact ih

theorem putV_eq_insertKV {α : Type} (k : String) (v : α) (m : List (KV α)) :
    putV k v m = insertKV k v m := by
  change putV.go k v [] m = insertKV k v m
  rw [putV_go_eq_insertKV]
  rfl

theorem lookupQ_insertKV_same {α : Type} (k : String) (v : α) :
    ∀ m : List (KV α), lookupQ k (insertKV k v m) = some v
  | [] => by simp [insertKV, lookupQ]
  | x :: xs => by
      by_cases hxk : x.k == k
      · simp [insertKV, lookupQ, hxk]
      · by_cases hkx : k < x.k
        · simp [insertKV, lookupQ, hxk, hkx]
        · have hxkk : x.k < k := by
            apply string_lt_of_ne_not_gt
            · exact ne_of_beq_false (Bool.of_not_eq_true hxk)
            · exact hkx
          simp [insertKV, lookupQ, hxk, hkx, hxkk]
          exact lookupQ_insertKV_same k v xs

theorem lookupQ_insertKV_ne {α : Type} (q k : String) (v : α) (hne : q ≠ k) :
    ∀ m : List (KV α), lookupQ q (insertKV k v m) = lookupQ q m
  | [] => by
      have hqk : (k == q) = false := beq_false_of_ne (fun h => hne h.symm)
      simp [insertKV, lookupQ, hqk]
  | x :: xs => by
      by_cases hxk : x.k == k
      · have hxke : x.k = k := eq_of_beq hxk
        subst k
        have hxq : x.k ≠ q := fun h => hne h.symm
        simp [insertKV, lookupQ, hxk, hxq]
      · have hxne : x.k ≠ k := ne_of_beq_false (Bool.of_not_eq_true hxk)
        have hxkfalse : (x.k == k) = false := beq_false_of_ne hxne
        by_cases hkx : k < x.k
        · have hqk : (k == q) = false := beq_false_of_ne (fun h => hne h.symm)
          simp only [insertKV, lookupQ, hxkfalse, hkx, hqk, if_true, if_false]
          by_cases hkq : k < q
          · simp [hkq]
          · have hqklt : q < k := string_lt_of_ne_not_gt hne hkq
            have hqltx : q < x.k := string_lt_trans hqklt hkx
            have hxnotq : ¬ x.k < q := string_lt_asymm hqltx
            have hxneq : x.k ≠ q := fun h => (String.ne_of_lt hqltx) h.symm
            have hxneqb : (x.k == q) = false := beq_false_of_ne hxneq
            simp [hxneqb, hxnotq]
        · have hxlt : x.k < k := string_lt_of_ne_not_gt hxne hkx
          simp only [insertKV, lookupQ, hxkfalse, hkx, if_true, if_false]
          by_cases hxq : x.k == q
          · have hxqe : x.k = q := eq_of_beq hxq
            subst q
            simp [lookupQ]
          · have hxqne : x.k ≠ q := ne_of_beq_false (Bool.of_not_eq_true hxq)
            have hxqfalse : (x.k == q) = false := beq_false_of_ne hxqne
            simp only [lookupQ, hxqfalse, if_false]
            by_cases hxltq : x.k < q
            · simp [hxltq]
              exact lookupQ_insertKV_ne q k v hne xs
            · simp [hxltq]

def insertSImp (k : String) : List String → List String
  | [] => [k]
  | y :: ys =>
    if y == k then y :: ys
    else if k < y then k :: y :: ys
    else y :: insertSImp k ys

def removeSImp (k : String) : List String → List String
  | [] => []
  | y :: ys => if y == k then ys else y :: removeSImp k ys

theorem insertS_go_eq {k : String} :
    ∀ (rest acc : List String), insertS.go k acc rest = revAppend acc (insertSImp k rest)
  | [], acc => by simp [insertS.go, insertSImp]
  | y :: ys, acc => by
      by_cases hyk : y == k
      · simp [insertS.go, insertSImp, hyk]
      · by_cases hky : k < y
        · simp [insertS.go, insertSImp, hyk, hky]
        · have ih := insertS_go_eq (k := k) ys (y :: acc)
          simp [insertS.go, insertSImp, hyk, hky]
          exact ih

theorem insertS_eq (k xs) : insertS k xs = insertSImp k xs := by
  change insertS.go k [] xs = insertSImp k xs
  rw [insertS_go_eq]
  rfl

theorem removeS_go_eq {k : String} :
    ∀ (rest acc : List String), removeS.go k acc rest = revAppend acc (removeSImp k rest)
  | [], acc => by
      simp [removeS.go, removeSImp, Lib.OrderedMap.reverse]
  | y :: ys, acc => by
      by_cases hyk : y == k
      · simp [removeS.go, removeSImp, hyk]
      · have ih := removeS_go_eq (k := k) ys (y :: acc)
        simp [removeS.go, removeSImp, hyk]
        exact ih

theorem removeS_eq (k xs) : removeS k xs = removeSImp k xs := by
  change removeS.go k [] xs = removeSImp k xs
  rw [removeS_go_eq]
  rfl

theorem memS_insertSImp_same (k : String) :
    ∀ xs : List String, memS k (insertSImp k xs) = true
  | [] => by simp [insertSImp, memS]
  | y :: ys => by
      by_cases hyk : y == k
      · have hye : y = k := eq_of_beq hyk
        subst y
        simp [insertSImp, memS]
      · have hne : y ≠ k := ne_of_beq_false (Bool.of_not_eq_true hyk)
        have hykfalse : (y == k) = false := beq_false_of_ne hne
        by_cases hky : k < y
        · simp [insertSImp, memS, hykfalse, hky]
        · have hylt : y < k := string_lt_of_ne_not_gt hne hky
          simp [insertSImp, memS, hykfalse, hky, hylt]
          exact memS_insertSImp_same k ys

theorem memS_insertSImp_ne (q k : String) (hne : q ≠ k) :
    ∀ xs : List String, memS q (insertSImp k xs) = memS q xs
  | [] => by
      have hqk : (k == q) = false := beq_false_of_ne (fun h => hne h.symm)
      simp [insertSImp, memS, hqk]
  | y :: ys => by
      by_cases hyk : y == k
      · have hye : y = k := eq_of_beq hyk
        subst k
        have hyq : y ≠ q := fun h => hne h.symm
        simp [insertSImp, memS, hyk, beq_false_of_ne hyq]
      · have hyne : y ≠ k := ne_of_beq_false (Bool.of_not_eq_true hyk)
        have hykfalse : (y == k) = false := beq_false_of_ne hyne
        by_cases hky : k < y
        · have hqk : (k == q) = false := beq_false_of_ne (fun h => hne h.symm)
          simp only [insertSImp, memS, hykfalse, hky, hqk, if_true, if_false, Bool.false_and]
          by_cases hkq : k < q
          · simp [hkq]
          · have hqklt : q < k := string_lt_of_ne_not_gt hne hkq
            have hqty : q < y := string_lt_trans hqklt hky
            have hynotq : ¬ y < q := string_lt_asymm hqty
            have hyneq : y ≠ q := fun h => (String.ne_of_lt hqty) h.symm
            have hyqfalse : (y == q) = false := beq_false_of_ne hyneq
            simp [hyqfalse, hynotq]
        · have hylt : y < k := string_lt_of_ne_not_gt hyne hky
          simp only [insertSImp, memS, hykfalse, hky, if_true, if_false]
          by_cases hyq : y == q
          · simp [hyq]
          · have hyqne : y ≠ q := ne_of_beq_false (Bool.of_not_eq_true hyq)
            have hyqfalse : (y == q) = false := beq_false_of_ne hyqne
            simp only [memS, hyqfalse, if_false]
            by_cases hyltq : y < q
            · simp [hyltq]
              exact memS_insertSImp_ne q k hne ys
            · simp [hyltq]

theorem memS_insertS_same (k xs) : memS k (insertS k xs) = true := by
  rw [insertS_eq]
  exact memS_insertSImp_same k xs

theorem memS_insertS_ne (q k : String) (hne : q ≠ k) (xs : List String) :
    memS q (insertS k xs) = memS q xs := by
  rw [insertS_eq]
  exact memS_insertSImp_ne q k hne xs



theorem lookupQ_putV_same {α : Type} (k : String) (v : α) (m : List (KV α)) :
    lookupQ k (putV k v m) = some v := by
  rw [putV_eq_insertKV]
  exact lookupQ_insertKV_same k v m

theorem lookupQ_putV_ne {α : Type} (q k : String) (v : α) (hne : q ≠ k)
    (m : List (KV α)) : lookupQ q (putV k v m) = lookupQ q m := by
  rw [putV_eq_insertKV]
  exact lookupQ_insertKV_ne q k v hne m

theorem weightAt_putV_same (k : String) (cell : Cell Bool) (m : List (KV (Cell Bool))) :
    weightAt false (putV k cell m) k = cell.w := by
  unfold weightAt
  rw [lookupQ_putV_same]

theorem weightAt_putV_ne (q k : String) (cell : Cell Bool) (hne : q ≠ k)
    (m : List (KV (Cell Bool))) :
    weightAt false (putV k cell m) q = weightAt false m q := by
  unfold weightAt
  rw [lookupQ_putV_ne q k cell hne]

theorem foldTimes_bool (acc : Bool) (ps : List String) (val : String → Bool) :
    foldTimes (fun a b => a && b) acc ps val = (acc && ps.all val) := by
  induction ps generalizing acc with
  | nil => simp only [foldTimes, List.all, Bool.and_true]
  | cons p ps ih =>
      simp only [foldTimes, List.all, ih]
      cases acc <;> cases val p <;> cases ps.all val <;> rfl

/-- Boolean semiring instance used by the production callers. -/
def boolSemiring : Lib.Hyper.Semiring Bool where
  zero := false
  one := true
  plus := fun a b => a || b
  times := fun a b => a && b

/-- Boolean equality test used by the production callers. -/
def sameBool (a b : Bool) : Bool := a == b

/-- A finite census of executable string keys.  `finOf` is meaningfully
specified on census keys by the inverse law; keys outside the census are
irrelevant under the well-formedness hypotheses of the final theorem. -/
structure Census (n : Nat) where
  keyAt : Fin n → String
  finOf : String → Fin n
  finOf_keyAt : ∀ i, finOf (keyAt i) = i

namespace Census

def inCensus {n : Nat} (C : Census n) (k : String) : Prop :=
  ∃ i, C.keyAt i = k

def liftNQ {n : Nat} (C : Census n) (x : Lib.Hyper.NQ) : Fin n :=
  C.finOf (Lib.Hyper.nqKey x)

def liftEdge {n : Nat} (C : Census n) (e : Lib.Hyper.Edge Bool) :
    Round2.Hypergraph.Edge n where
  head := C.liftNQ e.head
  prem := (Lib.Hyper.uniquePrem e.prem).map C.liftNQ

def liftGraph {n : Nat} (C : Census n) (es : List (Lib.Hyper.Edge Bool)) :
    Round2.Hypergraph.Graph n :=
  es.map C.liftEdge

end Census

/-- First index of a key in a nonempty key enumeration, totalized with index
zero for absent keys.  Absent keys are irrelevant under `EdgeWell`; census
keys use the inverse law below. -/
def finIdxOf (keys : List String) (hne : keys ≠ []) (k : String) : Fin keys.length :=
  let idx := keys.findIdx (· == k)
  if h : idx < keys.length then ⟨idx, h⟩ else ⟨0, List.length_pos.mpr hne⟩

theorem finIdxOf_keyAt (keys : List String) (hne : keys ≠ []) (hnodup : keys.Nodup)
    (i : Fin keys.length) :
    finIdxOf keys hne (keys.get i) = i := by
  unfold finIdxOf
  have hidxi : keys.findIdx (· == keys.get i) = i := by
    rw [List.findIdx_eq i.isLt]
    constructor
    · rw [List.get_eq_getElem keys i]
      exact beq_iff_eq.mpr rfl
    · intro j hji
      have hjlt : j < keys.length := Nat.lt_trans hji i.isLt
      have hneji : keys[j] ≠ keys[i] := by
        exact (List.pairwise_iff_getElem.mp hnodup) j i hjlt i.isLt hji
      rw [List.get_eq_getElem keys i]
      exact beq_eq_false_iff_ne.mpr hneji
  rw [hidxi]
  rw [dif_pos i.isLt]

/-- A finite census enumerated by a nonempty nodup key list. -/
def censusOfKeys (keys : List String) (hne : keys ≠ []) (hnodup : keys.Nodup) :
    Census keys.length where
  keyAt i := keys.get i
  finOf k := finIdxOf keys hne k
  finOf_keyAt i := finIdxOf_keyAt keys hne hnodup i

/-- Executable Boolean truth of one key in a value map. -/
def execTruth (m : List (KV (Lib.Hyper.Cell Bool))) (k : String) : Bool :=
  Lib.Hyper.weightAt false m k

def Census.liftState {n : Nat} (C : Census n) (m : List (KV (Lib.Hyper.Cell Bool))) :
    Round2.BVec n :=
  fun i => execTruth m (C.keyAt i)

theorem Census.keyAt_injective {n : Nat} (C : Census n) {i j : Fin n}
    (h : C.keyAt i = C.keyAt j) : i = j := by
  have hf := congrArg C.finOf h
  rw [C.finOf_keyAt, C.finOf_keyAt] at hf
  exact hf

theorem Census.execTruth_inCensus {n : Nat} (C : Census n)
    (m : List (KV (Lib.Hyper.Cell Bool))) (x : Lib.Hyper.NQ)
    (hin : C.inCensus (Lib.Hyper.nqKey x)) :
    execTruth m (Lib.Hyper.nqKey x) = C.liftState m (C.liftNQ x) := by
  obtain ⟨i, hi⟩ := hin
  unfold Census.liftState Census.liftNQ
  rw [← hi]
  rw [C.finOf_keyAt i]

theorem Census.prem_all_eq_liftState {n : Nat} (C : Census n)
    (m : List (KV (Lib.Hyper.Cell Bool))) :
    ∀ ps : List Lib.Hyper.NQ,
      (∀ p ∈ ps, C.inCensus (Lib.Hyper.nqKey p)) →
      (ps.map Lib.Hyper.nqKey).all (fun k => execTruth m k) =
        (ps.map C.liftNQ).all (C.liftState m)
  | [], _ => rfl
  | p :: ps, hwf => by
      have hp : C.inCensus (Lib.Hyper.nqKey p) := hwf p (by simp)
      have htail : ∀ q ∈ ps, C.inCensus (Lib.Hyper.nqKey q) := by
        intro q hq
        exact hwf q (by simp [hq])
      simp [List.map, List.all, C.execTruth_inCensus m p hp,
        Census.prem_all_eq_liftState C m ps htail]

theorem Census.contrib_eq_enabled {n : Nat} (C : Census n)
    (m : List (KV (Lib.Hyper.Cell Bool))) (e : Lib.Hyper.Edge Bool)
    (hw : e.w = true)
    (hwf : ∀ p ∈ Lib.Hyper.uniquePrem e.prem, C.inCensus (Lib.Hyper.nqKey p)) :
    Lib.Hyper.foldTimes boolSemiring.times e.w
        ((Lib.Hyper.uniquePrem e.prem).map Lib.Hyper.nqKey)
        (fun k => execTruth m k) =
      Round2.Hypergraph.enabled (C.liftState m) (C.liftEdge e) := by
  unfold boolSemiring at *
  rw [hw]
  change Lib.Hyper.foldTimes (fun a b => a && b) true
      ((Lib.Hyper.uniquePrem e.prem).map Lib.Hyper.nqKey)
      (fun k => execTruth m k) = _
  rw [foldTimes_bool]
  simp only [Bool.true_and]
  exact Census.prem_all_eq_liftState C m (Lib.Hyper.uniquePrem e.prem) hwf

/-- Canonical Boolean edge conditions used by the refinement theorem. -/
def EdgeWell {n : Nat} (C : Census n) (e : Lib.Hyper.Edge Bool) : Prop :=
  e.w = true ∧
  Lib.Hyper.candidatePrem e = false ∧
  C.inCensus (Lib.Hyper.nqKey e.head) ∧
  ∀ p ∈ Lib.Hyper.uniquePrem e.prem, C.inCensus (Lib.Hyper.nqKey p)

/-- Every true executable key is visible in `got`.  This is the exact
visibility invariant of the worklist algorithm: base keys start visible, and
whenever an application makes a head true that head has been inserted.  It is
weaker than requiring every census key to be visible initially. -/
def TruthVisible (st : Lib.Hyper.St Bool) : Prop :=
  ∀ k, execTruth st.value k = true → Lib.Hyper.memS k st.got = true

def edgeContrib (e : Lib.Hyper.Edge Bool) (st : Lib.Hyper.St Bool) : Bool :=
  Lib.Hyper.foldTimes boolSemiring.times e.w
    (List.map Lib.Hyper.nqKey (Lib.Hyper.uniquePrem e.prem))
    (fun p => Lib.Hyper.weightAt boolSemiring.zero st.value p)

def edgeOld (e : Lib.Hyper.Edge Bool) (st : Lib.Hyper.St Bool) : Bool :=
  Lib.Hyper.weightAt boolSemiring.zero st.value (Lib.Hyper.nqKey e.head)

def edgeNew (e : Lib.Hyper.Edge Bool) (st : Lib.Hyper.St Bool) : Bool :=
  boolSemiring.plus (edgeOld e st) (edgeContrib e st)

def edgeJust (e : Lib.Hyper.Edge Bool) (st : Lib.Hyper.St Bool) : Bool :=
  !Lib.Hyper.candidatePrem e && Lib.Hyper.allEarlier st.got
    (List.map Lib.Hyper.nqKey (Lib.Hyper.uniquePrem e.prem))

def edgeChanged (e : Lib.Hyper.Edge Bool) (st : Lib.Hyper.St Bool) : Bool :=
  edgeJust e st && !sameBool (edgeOld e st) (edgeNew e st)

/-- A Boolean edge changes only by raising its head from false to true. -/
theorem edgeChanged_old_false_new_true (e : Lib.Hyper.Edge Bool)
    (st : Lib.Hyper.St Bool) (hchanged : edgeChanged e st = true) :
    edgeOld e st = false ∧ edgeNew e st = true := by
  cases ho : edgeOld e st <;> cases hc : edgeContrib e st <;>
    simp [edgeChanged, edgeNew, boolSemiring, sameBool, ho, hc] at hchanged ⊢

/-- The exact state after one nontrivial `applyEdges.go` edge application. -/
def applyOneSt (e : Lib.Hyper.Edge Bool) (st : Lib.Hyper.St Bool) : Lib.Hyper.St Bool :=
  let hk := Lib.Hyper.nqKey e.head
  let just := edgeJust e st
  let changed := edgeChanged e st
  let push := changed && !Lib.Hyper.memS hk st.queued
  { value := if changed = true then Lib.Hyper.putV hk { nq := e.head, w := edgeNew e st } st.value else st.value
    order := if just = true then e :: st.order else st.order
    got := if just = true then Lib.Hyper.insertS hk st.got else st.got
    applied := st.applied + 1
    fuel := st.fuel - 1
    work := if push = true then hk :: st.work else st.work
    queued := if push = true then Lib.Hyper.insertS hk st.queued else st.queued }

/-- The executable one-edge state records that strict Boolean progress at
the same canonical head key. -/
theorem edgeChanged_head_progress (e : Lib.Hyper.Edge Bool)
    (st : Lib.Hyper.St Bool) (hchanged : edgeChanged e st = true) :
    execTruth st.value (Lib.Hyper.nqKey e.head) = false ∧
      execTruth (applyOneSt e st).value (Lib.Hyper.nqKey e.head) = true := by
  obtain ⟨hold, hnew⟩ := edgeChanged_old_false_new_true e st hchanged
  constructor
  · exact hold
  · change execTruth
        (if edgeChanged e st = true then
          Lib.Hyper.putV (Lib.Hyper.nqKey e.head) { nq := e.head, w := edgeNew e st } st.value
         else st.value) (Lib.Hyper.nqKey e.head) = true
    rw [if_pos hchanged]
    change Lib.Hyper.weightAt false
      (Lib.Hyper.putV (Lib.Hyper.nqKey e.head) { nq := e.head, w := edgeNew e st } st.value)
      (Lib.Hyper.nqKey e.head) = true
    rw [weightAt_putV_same]
    exact hnew

theorem applyEdges_go_cons (e : Lib.Hyper.Edge Bool) (et : List (Lib.Hyper.Edge Bool))
    (st : Lib.Hyper.St Bool) (hfuel : ¬ st.fuel ≤ 0) :
    Lib.Hyper.applyEdges.go boolSemiring sameBool (e :: et) st =
      Lib.Hyper.applyEdges.go boolSemiring sameBool et (applyOneSt e st) := by
  rw [Lib.Hyper.applyEdges.go.eq_2]
  simp [hfuel, applyOneSt, edgeContrib, edgeOld, edgeNew, edgeJust, edgeChanged]

theorem allEarlier_of_truthVisible_keys (st : Lib.Hyper.St Bool) (tv : TruthVisible st) :
    ∀ ps : List String, ps.all (fun k => execTruth st.value k) = true →
      Lib.Hyper.allEarlier st.got ps = true
  | [], _ => rfl
  | p :: ps, h => by
      change (execTruth st.value p && ps.all (fun k => execTruth st.value k)) = true at h
      rw [Bool.and_eq_true] at h
      have hp : Lib.Hyper.memS p st.got = true := tv p h.1
      simp [Lib.Hyper.allEarlier, hp, allEarlier_of_truthVisible_keys st tv ps h.2]

theorem truthVisible_edgeJust {n : Nat} (C : Census n) (e : Edge Bool)
    (st : St Bool) (well : EdgeWell C e) (tv : TruthVisible st)
    (hc : edgeContrib e st = true) :
    edgeJust e st = true := by
  obtain ⟨hw, hcand, hhead, hprem⟩ := well
  have hkeys : ((uniquePrem e.prem).map nqKey).all (fun k => execTruth st.value k) = true := by
    unfold edgeContrib boolSemiring at hc
    rw [hw, foldTimes_bool] at hc
    exact hc
  have hall : allEarlier st.got ((uniquePrem e.prem).map nqKey) = true :=
    allEarlier_of_truthVisible_keys st tv _ hkeys
  simp [edgeJust, hcand, hall]

theorem execTruth_applyOne_infl (e : Lib.Hyper.Edge Bool) (st : Lib.Hyper.St Bool)
    (q : String) (hq : execTruth st.value q = true) :
    execTruth (applyOneSt e st).value q = true := by
  change execTruth
      (if edgeChanged e st = true then
        Lib.Hyper.putV (Lib.Hyper.nqKey e.head) { nq := e.head, w := edgeNew e st } st.value
       else st.value) q = true
  simp only [execTruth]
  by_cases hchg : edgeChanged e st = true
  · rw [if_pos hchg]
    by_cases hqeq : q = Lib.Hyper.nqKey e.head
    · subst q
      rw [weightAt_putV_same]
      have hold : edgeOld e st = true := hq
      unfold edgeNew
      rw [hold]
      cases edgeContrib e st <;> rfl
    · rw [weightAt_putV_ne q (Lib.Hyper.nqKey e.head) { nq := e.head, w := edgeNew e st } hqeq]
      exact hq
  · rw [if_neg hchg]
    exact hq

theorem execTruth_applyOne_ne_head (e : Lib.Hyper.Edge Bool) (st : Lib.Hyper.St Bool)
    (q : String) (hq : q ≠ Lib.Hyper.nqKey e.head) :
    execTruth (applyOneSt e st).value q = execTruth st.value q := by
  change execTruth
      (if edgeChanged e st = true then
        Lib.Hyper.putV (Lib.Hyper.nqKey e.head) { nq := e.head, w := edgeNew e st } st.value
       else st.value) q = execTruth st.value q
  simp only [execTruth]
  by_cases hchg : edgeChanged e st = true
  · rw [if_pos hchg, weightAt_putV_ne q (Lib.Hyper.nqKey e.head) { nq := e.head, w := edgeNew e st } hq]
  · rw [if_neg hchg]

theorem truthVisible_applyOne (e : Lib.Hyper.Edge Bool)
    (st : Lib.Hyper.St Bool) (tv : TruthVisible st) :
    TruthVisible (applyOneSt e st) := by
  intro k hktrue
  by_cases hjust : edgeJust e st = true
  · have hshape : (applyOneSt e st).got = Lib.Hyper.insertS (Lib.Hyper.nqKey e.head) st.got := by
      change (if edgeJust e st = true then Lib.Hyper.insertS (Lib.Hyper.nqKey e.head) st.got else st.got) =
        Lib.Hyper.insertS (Lib.Hyper.nqKey e.head) st.got
      rw [if_pos hjust]
    rw [hshape]
    by_cases hq : k = Lib.Hyper.nqKey e.head
    · subst k
      exact memS_insertS_same _ _
    · rw [memS_insertS_ne k (Lib.Hyper.nqKey e.head) hq]
      have hkold : execTruth st.value k = true := by
        have hne := execTruth_applyOne_ne_head e st k hq
        rw [hne] at hktrue
        exact hktrue
      exact tv k hkold
  · have hchgfalse : edgeChanged e st = false := by
      have hjustfalse : edgeJust e st = false := Bool.of_not_eq_true hjust
      unfold edgeChanged
      rw [hjustfalse]
      rfl
    have hvalue : (applyOneSt e st).value = st.value := by
      change (if edgeChanged e st = true then
          Lib.Hyper.putV (Lib.Hyper.nqKey e.head) { nq := e.head, w := edgeNew e st } st.value
        else st.value) = st.value
      rw [if_neg (by rw [hchgfalse]; exact Bool.noConfusion)]
    have hgot : (applyOneSt e st).got = st.got := by
      change (if edgeJust e st = true then Lib.Hyper.insertS (Lib.Hyper.nqKey e.head) st.got else st.got) = st.got
      rw [if_neg hjust]
    rw [hgot]
    have hkold : execTruth st.value k = true := by
      rw [hvalue] at hktrue
      exact hktrue
    exact tv k hkold

theorem applyOne_value {n : Nat} (C : Census n) (e : Edge Bool)
    (st : St Bool) (well : EdgeWell C e) (tv : TruthVisible st) (q : String) :
    execTruth (applyOneSt e st).value q =
      (execTruth st.value q || (decide (q = nqKey e.head) && edgeContrib e st)) := by
  by_cases hc : edgeContrib e st = true
  · have hjust : edgeJust e st = true := truthVisible_edgeJust C e st well tv hc
    change execTruth
        (if edgeChanged e st = true then
          putV (nqKey e.head) { nq := e.head, w := edgeNew e st } st.value
         else st.value) q =
      (execTruth st.value q || (decide (q = nqKey e.head) && edgeContrib e st))
    simp only [execTruth]
    by_cases hchg : edgeChanged e st = true
    · rw [if_pos hchg]
      by_cases hq : q = nqKey e.head
      · subst q
        rw [weightAt_putV_same]
        simp [execTruth, edgeNew, edgeOld, boolSemiring]
      · rw [weightAt_putV_ne q (nqKey e.head) { nq := e.head, w := edgeNew e st } hq]
        simp [hq, execTruth]
    · rw [if_neg hchg]
      by_cases hq : q = nqKey e.head
      · subst q
        have hchgfalse : edgeChanged e st = false := Bool.of_not_eq_true hchg
        have hnot : (!sameBool (edgeOld e st) (edgeNew e st)) = false := by
          unfold edgeChanged at hchgfalse
          rw [hjust] at hchgfalse
          simpa using hchgfalse
        have hsame : sameBool (edgeOld e st) (edgeNew e st) = true := by
          cases h : sameBool (edgeOld e st) (edgeNew e st)
          · simp [h] at hnot
          · rfl
        have holdnew : edgeOld e st = edgeNew e st := eq_of_beq hsame
        simpa [edgeOld, edgeNew, boolSemiring] using holdnew
      · simp [hq, execTruth]
  · have hcfalse : edgeContrib e st = false := Bool.of_not_eq_true hc
    have hnew : edgeNew e st = edgeOld e st := by
      unfold edgeNew
      rw [hcfalse]
      cases edgeOld e st <;> rfl
    have hsame : sameBool (edgeOld e st) (edgeNew e st) = true := by
      rw [hnew]
      cases edgeOld e st <;> rfl
    have hchgfalse : edgeChanged e st = false := by
      unfold edgeChanged
      rw [hsame]
      cases edgeJust e st <;> rfl
    have hnotchg : ¬ edgeChanged e st = true := by
      rw [hchgfalse]
      exact Bool.noConfusion
    change execTruth
        (if edgeChanged e st = true then
          putV (nqKey e.head) { nq := e.head, w := edgeNew e st } st.value
         else st.value) q =
      (execTruth st.value q || (decide (q = nqKey e.head) && edgeContrib e st))
    rw [if_neg hnotchg]
    simp [execTruth, hcfalse]


theorem applyOne_fire {n : Nat} (C : Census n) (E : Graph n) (e : Edge Bool)
    (st : St Bool) (well : EdgeWell C e) (cover : TruthVisible st)
    (hmem : C.liftEdge e ∈ E) (i : Fin n) :
    execTruth (applyOneSt e st).value (C.keyAt i) =
      fire E (C.liftState st.value) (C.liftEdge e) i := by
  rw [applyOne_value C e st well cover]
  obtain ⟨hw, hcand, hhead, hprem⟩ := well
  have hcontrib : edgeContrib e st = enabled (C.liftState st.value) (C.liftEdge e) := by
    unfold edgeContrib
    exact C.contrib_eq_enabled st.value e hw hprem
  obtain ⟨j, hj⟩ := hhead
  have hiff : (C.keyAt i = nqKey e.head) ↔ i = j := by
    constructor
    · intro h
      apply C.keyAt_injective
      rw [h, hj]
    · intro h
      subst i
      exact hj
  have hlift : C.liftNQ e.head = j := by
    unfold Census.liftNQ
    rw [← hj, C.finOf_keyAt]
  rw [hcontrib]
  have hmemdec : decide (C.liftEdge e ∈ E) = true := by
    simpa using hmem
  by_cases hen : enabled (C.liftState st.value) (C.liftEdge e) = true
  · have hfire : fire E (C.liftState st.value) (C.liftEdge e) =
        mark (C.liftState st.value) j := by
      unfold fire
      rw [hmemdec, hen]
      change mark (C.liftState st.value) (C.liftNQ e.head) = mark (C.liftState st.value) j
      rw [hlift]
    rw [hfire]
    simp [mark, hiff, Census.liftState, hen]
  · have henfalse : enabled (C.liftState st.value) (C.liftEdge e) = false :=
      Bool.of_not_eq_true hen
    have hfire : fire E (C.liftState st.value) (C.liftEdge e) =
        C.liftState st.value := by
      unfold fire
      rw [hmemdec, henfalse]
      simp
    rw [hfire]
    simp [hiff, henfalse, Census.liftState]


theorem applyEdges_go_simulate {n : Nat} (C : Census n) (E : Graph n)
    (batch : List (Edge Bool)) :
      ∀ (st st' : St Bool),
      (∀ e ∈ batch, EdgeWell C e) →
      (∀ e ∈ batch, C.liftEdge e ∈ E) →
      TruthVisible st →
      Lib.Hyper.applyEdges.go boolSemiring sameBool batch st = Cont.go st' →
      ∀ i, execTruth st'.value (C.keyAt i) =
        runSched E (C.liftState st.value) (batch.map C.liftEdge) i := by
  induction batch with
  | nil =>
      intro st st' _ _ cover hres
      rw [Lib.Hyper.applyEdges.go.eq_1] at hres
      have hst : st = st' := Lib.Hyper.Cont.go.inj hres
      subst st'
      intro i
      rfl
  | cons e et ih =>
      intro st st' hwf hmem cover hres
      by_cases hfuel : st.fuel ≤ 0
      · rw [Lib.Hyper.applyEdges.go.eq_2] at hres
        simp [hfuel] at hres
      · rw [applyEdges_go_cons e et st hfuel] at hres
        have hstate : C.liftState (applyOneSt e st).value =
            fire E (C.liftState st.value) (C.liftEdge e) := by
          funext i
          exact applyOne_fire C E e st (hwf e (by simp)) cover (hmem e (by simp)) i
        have ihres := ih (applyOneSt e st) st'
          (by intro f hf; exact hwf f (by simp [hf]))
          (by intro f hf; exact hmem f (by simp [hf]))
          (truthVisible_applyOne e st cover) hres
        intro i
        have hij := ihres i
        rw [hstate] at hij
        simpa [runSched] using hij


theorem runSched_append {n : Nat} (E : Round2.Hypergraph.Graph n) (s : BVec n) :
    ∀ xs ys, runSched E s (xs ++ ys) = runSched E (runSched E s xs) ys
  | [], ys => rfl
  | x :: xs, ys => by
      simp [runSched, runSched_append E (fire E s x) xs ys]

theorem truthVisible_applyEdges_go {n : Nat} (C : Census n) :
    ∀ (batch : List (Edge Bool)) (st st' : St Bool),
      Lib.Hyper.applyEdges.go boolSemiring sameBool batch st = Cont.go st' →
      TruthVisible st → TruthVisible st' := by
  intro batch
  induction batch with
  | nil =>
      intro st st' hres cover
      rw [Lib.Hyper.applyEdges.go.eq_1] at hres
      have hst : st = st' := Lib.Hyper.Cont.go.inj hres
      subst st'
      exact cover
  | cons e et ih =>
      intro st st' hres cover
      by_cases hfuel : st.fuel ≤ 0
      · rw [Lib.Hyper.applyEdges.go.eq_2] at hres
        simp [hfuel] at hres
      · rw [applyEdges_go_cons e et st hfuel] at hres
        exact ih (applyOneSt e st) st' hres (truthVisible_applyOne e st cover)

def MemWell {n : Nat} (C : Census n) (E : Graph n) (m : Mem Bool) : Prop :=
  ∀ q e, e ∈ m.fetch.byPrem q → EdgeWell C e ∧ C.liftEdge e ∈ E

theorem run_loop_simulate {n : Nat} (C : Census n) (E : Graph n) (m : Mem Bool)
    (mwell : MemWell C E m) :
    ∀ (guard : Nat) (st : St Bool) (p : Pack Bool),
      TruthVisible st →
      Lib.Hyper.run.loop sameBool boolSemiring m guard st = Ans.ok p →
      ∃ sched : List (Round2.Hypergraph.Edge n),
        ∀ i, execTruth p.value (C.keyAt i) =
          runSched E (C.liftState st.value) sched i := by
  intro guard
  induction guard with
  | zero =>
      intro st p cover hres
      rw [Lib.Hyper.run.loop.eq_1] at hres
      cases hres
  | succ g ih =>
      intro st p cover hres
      cases hwork : st.work with
      | nil =>
          rw [Lib.Hyper.run.loop.eq_2 sameBool boolSemiring m st (g+1) (by simp) hwork] at hres
          cases hres
          refine ⟨[], ?_⟩
          intro i
          rfl
      | cons key rest =>
          rw [Lib.Hyper.run.loop.eq_3 sameBool boolSemiring m st g key rest hwork] at hres
          let popSt : St Bool :=
            { value := st.value, order := st.order, got := st.got, applied := st.applied,
              fuel := st.fuel, work := rest, queued := removeS key st.queued }
          cases happ : applyEdges boolSemiring sameBool (m.fetch.byPrem (splitKey key)) popSt with
          | stop mid =>
              simp [happ] at hres
          | go mid =>
              simp [happ] at hres
              have popcover : TruthVisible popSt := by
                intro k hk
                exact cover k hk
              have batchsim := applyEdges_go_simulate C E (m.fetch.byPrem (splitKey key)) popSt mid
                (by intro e he; exact (mwell (splitKey key) e he).1)
                (by intro e he; exact (mwell (splitKey key) e he).2)
                popcover happ
              have midcover : TruthVisible mid :=
                truthVisible_applyEdges_go C (m.fetch.byPrem (splitKey key)) popSt mid happ popcover
              obtain ⟨sched2, hsched2⟩ := ih mid p midcover hres
              refine ⟨(m.fetch.byPrem (splitKey key)).map C.liftEdge ++ sched2, ?_⟩
              intro i
              have hmid : C.liftState mid.value =
                  runSched E (C.liftState popSt.value)
                    ((m.fetch.byPrem (splitKey key)).map C.liftEdge) := by
                funext j
                exact batchsim j
              have hi := hsched2 i
              rw [hmid] at hi
              change execTruth p.value (C.keyAt i) =
                runSched E (runSched E (C.liftState st.value)
                  ((m.fetch.byPrem (splitKey key)).map C.liftEdge)) sched2 i at hi
              rw [← runSched_append] at hi
              exact hi


/-- Soundness half of the refinement: every Boolean fact true in a successful
executable worklist state is in the Round2 least closure from the same initial
state.  The missing half for full equality is saturation/completeness of the
worklist discipline. -/
theorem run_loop_sound {n : Nat} (C : Census n) (E : Round2.Hypergraph.Graph n)
    (m : Lib.Hyper.Mem Bool) (mwell : MemWell C E m)
    (guard : Nat) (st : Lib.Hyper.St Bool) (p : Lib.Hyper.Pack Bool)
    (cover : TruthVisible st)
    (hres : Lib.Hyper.run.loop sameBool boolSemiring m guard st = Lib.Hyper.Ans.ok p)
    (i : Fin n) (htrue : execTruth p.value (C.keyAt i) = true) :
    Round2.Hypergraph.closure E (C.liftState st.value) i = true := by
  obtain ⟨sched, hsched⟩ := run_loop_simulate C E m mwell guard st p cover hres
  have hrun : Round2.Hypergraph.runSched E (C.liftState st.value) sched i = true := by
    rw [← hsched i]
    exact htrue
  exact Round2.Hypergraph.run_le_closure E (C.liftState st.value) sched i hrun

/-- The final simulation statement shape.  The proof is developed below in
small executable-state lemmas; this declaration is the anchor consumed by the
receipt and by later instance documents. -/
def Simulates {n : Nat} (C : Census n) (es : List (Lib.Hyper.Edge Bool))
    (base : List (KV (Lib.Hyper.Cell Bool))) (p : Lib.Hyper.Pack Bool) : Prop :=
  ∀ i, execTruth p.value (C.keyAt i) =
    Round2.Hypergraph.closure (C.liftGraph es) (fun j => execTruth base (C.keyAt j)) i


def countS (k : String) : List String → Nat
  | [] => 0
  | x :: xs => (if x = k then 1 else 0) + countS k xs

theorem countS_cons (k x : String) (xs : List String) :
    countS k (x :: xs) = (if x = k then 1 else 0) + countS k xs := rfl

theorem count_pos_of_memS (k : String) :
    ∀ xs, memS k xs = true → 0 < countS k xs
  | [], h => by simp [memS] at h
  | x :: xs, h => by
      rw [Lib.Hyper.memS.eq_2] at h
      by_cases hx : x == k
      · have hxeq : x = k := eq_of_beq hx
        rw [countS_cons, if_pos hxeq]
        omega
      · have hxne : x ≠ k := ne_of_beq_false (Bool.of_not_eq_true hx)
        rw [countS_cons, if_neg hxne]
        have hxfalse : (x == k) = false := Bool.of_not_eq_true hx
        rw [hxfalse] at h
        simp only [Bool.false_eq_true, if_false] at h
        by_cases hlt : x < k
        · rw [if_pos hlt] at h
          exact by simpa using count_pos_of_memS k xs h
        · rw [if_neg hlt] at h
          cases h

theorem countS_revAppend (k : String) :
    ∀ acc ys : List String,
      countS k (Lib.OrderedMap.revAppend acc ys) = countS k acc + countS k ys
  | [], ys => by
      rw [Lib.OrderedMap.revAppend.eq_1]
      simp [countS]
  | x :: xs, ys => by
      rw [Lib.OrderedMap.revAppend.eq_2]
      rw [countS_revAppend k xs (x :: ys)]
      rw [countS_cons k x xs, countS_cons k x ys]
      omega

theorem countS_reverse (k : String) (xs : List String) :
    countS k (Lib.OrderedMap.reverse xs) = countS k xs := by
  rw [Lib.OrderedMap.reverse.eq_1, countS_revAppend]
  simp [countS]

theorem countS_removeS_go_ne (q x : String) (hne : q ≠ x) :
    ∀ rest acc : List String,
      countS q (Lib.Hyper.removeS.go x acc rest) = countS q acc + countS q rest
  | [], acc => by
      rw [Lib.Hyper.removeS.go.eq_1, countS_reverse]
      simp [countS]
  | y :: ys, acc => by
      rw [Lib.Hyper.removeS.go.eq_2]
      by_cases hyx : y == x
      · have hyxe : y = x := eq_of_beq hyx
        have hyq : y ≠ q := by
          intro h
          exact hne (h.symm.trans hyxe)
        rw [if_pos hyx]
        rw [countS_revAppend]
        rw [countS_cons q y ys, if_neg hyq]
        omega
      · have hyxfalse : (y == x) = false := Bool.of_not_eq_true hyx
        rw [if_neg hyx]
        rw [countS_removeS_go_ne q x hne ys (y :: acc)]
        rw [countS_cons q y acc, countS_cons q y ys]
        omega

theorem countS_removeS_ne (q x : String) (xs : List String) (hne : q ≠ x) :
    countS q (Lib.Hyper.removeS x xs) = countS q xs := by
  rw [Lib.Hyper.removeS.eq_1, countS_removeS_go_ne q x hne]
  simp [countS]

theorem countS_removeS_go_self (x : String) :
    ∀ rest acc : List String,
      countS x (Lib.Hyper.removeS.go x acc rest) =
        countS x acc + (countS x rest - 1)
  | [], acc => by
      rw [Lib.Hyper.removeS.go.eq_1, countS_reverse]
      simp [countS]
  | y :: ys, acc => by
      rw [Lib.Hyper.removeS.go.eq_2]
      by_cases hyx : y == x
      · have hyxe : y = x := eq_of_beq hyx
        rw [if_pos hyx]
        rw [countS_revAppend]
        subst y
        rw [countS_cons x x ys, if_pos rfl]
        omega
      · have hyxfalse : (y == x) = false := Bool.of_not_eq_true hyx
        have hyne : y ≠ x := ne_of_beq_false hyxfalse
        rw [if_neg hyx]
        rw [countS_removeS_go_self x ys (y :: acc)]
        rw [countS_cons x y acc, countS_cons x y ys, if_neg hyne]
        omega

theorem countS_removeS_self (x : String) (xs : List String) :
    countS x (Lib.Hyper.removeS x xs) = countS x xs - 1 := by
  rw [Lib.Hyper.removeS.eq_1, countS_removeS_go_self]
  simp [countS]


theorem countS_insertS_go_ne (q x : String) (hne : q ≠ x) :
    ∀ rest acc : List String,
      countS q (Lib.Hyper.insertS.go x acc rest) = countS q acc + countS q rest
  | [], acc => by
      rw [Lib.Hyper.insertS.go.eq_1, countS_revAppend]
      have hxq : x ≠ q := fun h => hne h.symm
      simp [countS, hxq]
  | y :: ys, acc => by
      rw [Lib.Hyper.insertS.go.eq_2]
      by_cases hyx : y == x
      · have hyxe : y = x := eq_of_beq hyx
        have hyq : y ≠ q := by
          intro h
          exact hne (h.symm.trans hyxe)
        rw [if_pos hyx]
        rw [countS_revAppend]
      · have hyxfalse : (y == x) = false := Bool.of_not_eq_true hyx
        rw [if_neg hyx]
        by_cases hxy : x < y
        · rw [if_pos hxy]
          rw [countS_revAppend]
          have hxq : x ≠ q := fun h => hne h.symm
          rw [countS_cons q x (y :: ys), if_neg hxq]
          omega
        · rw [if_neg hxy]
          rw [countS_insertS_go_ne q x hne ys (y :: acc)]
          rw [countS_cons q y acc, countS_cons q y ys]
          omega

theorem countS_insertS_ne (q x : String) (xs : List String) (hne : q ≠ x) :
    countS q (Lib.Hyper.insertS x xs) = countS q xs := by
  rw [Lib.Hyper.insertS.eq_1, countS_insertS_go_ne q x hne]
  simp [countS]

theorem countS_insertS_go_self_of_memS_false (x : String) :
    ∀ rest acc : List String,
      Lib.Hyper.memS x rest = false →
      countS x (Lib.Hyper.insertS.go x acc rest) =
        countS x acc + countS x rest + 1
  | [], acc, hm => by
      rw [Lib.Hyper.insertS.go.eq_1, countS_revAppend]
      simp [countS]
  | y :: ys, acc, hm => by
      rw [Lib.Hyper.insertS.go.eq_2]
      rw [Lib.Hyper.memS.eq_2] at hm
      by_cases hyx : y == x
      · rw [if_pos hyx] at hm
        cases hm
      · have hyxfalse : (y == x) = false := Bool.of_not_eq_true hyx
        have hyne : y ≠ x := ne_of_beq_false hyxfalse
        rw [if_neg hyx]
        rw [hyxfalse] at hm
        simp only [Bool.false_eq_true, if_false] at hm
        by_cases hxy : x < y
        · rw [if_pos hxy]
          rw [countS_revAppend]
          rw [countS_cons x x (y :: ys), if_pos rfl]
          rw [countS_cons x y ys, if_neg hyne]
          omega
        · rw [if_neg hxy]
          have hylt : y < x := string_lt_of_ne_not_gt hyne hxy
          rw [if_pos hylt] at hm
          rw [countS_insertS_go_self_of_memS_false x ys (y :: acc) hm]
          rw [countS_cons x y acc, countS_cons x y ys, if_neg hyne]
          omega

theorem countS_insertS_self_of_memS_false (x : String) (xs : List String)
    (hm : Lib.Hyper.memS x xs = false) :
    countS x (Lib.Hyper.insertS x xs) = countS x xs + 1 := by
  rw [Lib.Hyper.insertS.eq_1,
    countS_insertS_go_self_of_memS_false x xs [] hm]
  simp [countS]


theorem mem_of_countS_pos (k : String) :
    ∀ xs : List String, 0 < countS k xs → k ∈ xs
  | [], h => by
      simp [countS] at h
  | x :: xs, h => by
      rw [countS_cons] at h
      by_cases hx : x = k
      · subst x
        exact List.mem_cons_self k xs
      · rw [if_neg hx] at h
        have hh : 0 < countS k xs := by omega
        exact List.mem_cons_of_mem x (mem_of_countS_pos k xs hh)

def QueueInv (st : Lib.Hyper.St Bool) : Prop :=
  ∀ k, countS k st.queued = countS k st.work

theorem queueInv_applyOne (e : Lib.Hyper.Edge Bool) (st : Lib.Hyper.St Bool)
    (inv : QueueInv st) : QueueInv (NfCompose.HyperRefinement.applyOneSt e st) := by
  intro k
  let hk := Lib.Hyper.nqKey e.head
  have hshapeq : (NfCompose.HyperRefinement.applyOneSt e st).queued =
      (if (edgeChanged e st && !Lib.Hyper.memS hk st.queued) = true then Lib.Hyper.insertS hk st.queued else st.queued) := rfl
  have hshapew : (NfCompose.HyperRefinement.applyOneSt e st).work =
      (if (edgeChanged e st && !Lib.Hyper.memS hk st.queued) = true then hk :: st.work else st.work) := rfl
  rw [hshapeq, hshapew]
  by_cases hpush : (edgeChanged e st && !Lib.Hyper.memS hk st.queued) = true
  · rw [if_pos hpush, if_pos hpush]
    have hmemfalse : Lib.Hyper.memS hk st.queued = false := by
      cases hm : Lib.Hyper.memS hk st.queued
      · rfl
      · simp [hm] at hpush
    by_cases hkh : k = hk
    · subst k
      rw [countS_insertS_self_of_memS_false hk st.queued hmemfalse]
      rw [countS_cons hk hk st.work, if_pos rfl]
      have hi := inv hk
      omega
    · rw [countS_insertS_ne k hk st.queued hkh]
      have hhkk : hk ≠ k := fun h => hkh h.symm
      rw [countS_cons k hk st.work, if_neg hhkk]
      simpa using inv k
  · rw [if_neg hpush, if_neg hpush]
    exact inv k

theorem queueInv_pop (key : String) (rest : List String) (st : Lib.Hyper.St Bool)
    (hwork : st.work = key :: rest) (inv : QueueInv st) :
    QueueInv { st with work := rest, queued := Lib.Hyper.removeS key st.queued } := by
  intro k
  change countS k (Lib.Hyper.removeS key st.queued) = countS k rest
  by_cases hk : k = key
  · subst k
    rw [countS_removeS_self]
    have hi := inv key
    rw [hwork, countS_cons key key rest, if_pos rfl] at hi
    omega
  · rw [countS_removeS_ne k key st.queued hk]
    have hi := inv k
    have hkk : key ≠ k := fun h => hk h.symm
    rw [hwork, countS_cons k key rest, if_neg hkk] at hi
    simpa using hi

theorem memS_pos_count_work (st : Lib.Hyper.St Bool) (inv : QueueInv st)
    (k : String) (hm : Lib.Hyper.memS k st.queued = true) : k ∈ st.work := by
  have hc : 0 < countS k st.queued := count_pos_of_memS k st.queued hm
  have hw : 0 < countS k st.work := by
    rw [← inv k]
    exact hc
  exact mem_of_countS_pos k st.work hw

theorem work_mem_applyOne (e : Lib.Hyper.Edge Bool) (st : Lib.Hyper.St Bool)
    (k : String) (hk : k ∈ st.work) : k ∈ (NfCompose.HyperRefinement.applyOneSt e st).work := by
  let hh := Lib.Hyper.nqKey e.head
  have hshapew : (NfCompose.HyperRefinement.applyOneSt e st).work =
      (if (edgeChanged e st && !Lib.Hyper.memS hh st.queued) = true then hh :: st.work else st.work) := rfl
  rw [hshapew]
  by_cases hpush : (edgeChanged e st && !Lib.Hyper.memS hh st.queued) = true
  · rw [if_pos hpush]
    exact List.mem_cons_of_mem hh hk
  · rw [if_neg hpush]
    exact hk

theorem changed_head_mem_work_applyOne (e : Lib.Hyper.Edge Bool) (st : Lib.Hyper.St Bool)
    (inv : QueueInv st) (hchanged : edgeChanged e st = true) :
    Lib.Hyper.nqKey e.head ∈ (NfCompose.HyperRefinement.applyOneSt e st).work := by
  let hk := Lib.Hyper.nqKey e.head
  have hshapew : (NfCompose.HyperRefinement.applyOneSt e st).work =
      (if (edgeChanged e st && !Lib.Hyper.memS hk st.queued) = true then hk :: st.work else st.work) := rfl
  rw [hshapew]
  by_cases hpush : (edgeChanged e st && !Lib.Hyper.memS hk st.queued) = true
  · rw [if_pos hpush]
    exact List.mem_cons_self hk st.work
  · rw [if_neg hpush]
    have hmem : Lib.Hyper.memS hk st.queued = true := by
      cases hm : Lib.Hyper.memS hk st.queued
      · have hp : (edgeChanged e st && !Lib.Hyper.memS hk st.queued) = true := by
          rw [hchanged, hm]
          rfl
        exact False.elim (hpush hp)
      · rfl
    exact memS_pos_count_work st inv hk hmem



instance nqDecidableEq : DecidableEq Lib.Hyper.NQ
  | ⟨k1, q1⟩, ⟨k2, q2⟩ =>
    if hk : k1 = k2 then
      if hq : q1 = q2 then
        isTrue (by cases hk; cases hq; rfl)
      else
        isFalse (fun h => hq (by cases h; rfl))
    else
      isFalse (fun h => hk (by cases h; rfl))

instance edgeBoolDecidableEq : DecidableEq (Lib.Hyper.Edge Bool)
  | ⟨h1, p1, w1, i1⟩, ⟨h2, p2, w2, i2⟩ =>
    if hh : h1 = h2 then
      if hp : p1 = p2 then
        if hw : w1 = w2 then
          if hi : i1 = i2 then
            isTrue (by cases hh; cases hp; cases hw; cases hi; rfl)
          else
            isFalse (fun h => hi (by cases h; rfl))
        else
          isFalse (fun h => hw (by cases h; rfl))
      else
        isFalse (fun h => hp (by cases h; rfl))
    else
      isFalse (fun h => hh (by cases h; rfl))

def premKeys (e : Lib.Hyper.Edge Bool) : List String :=
  (Lib.Hyper.uniquePrem e.prem).map Lib.Hyper.nqKey

def Pending (st : Lib.Hyper.St Bool) (e : Lib.Hyper.Edge Bool) : Prop :=
  ∃ k, k ∈ premKeys e ∧ execTruth st.value k = true ∧ k ∈ st.work

def SatInv {n : Nat} (C : Census n) (es : List (Lib.Hyper.Edge Bool))
    (st : Lib.Hyper.St Bool) : Prop :=
  ∀ e, e ∈ es → EdgeWell C e → edgeContrib e st = true →
    execTruth st.value (Lib.Hyper.nqKey e.head) = true ∨ Pending st e

def PopInv {n : Nat} (C : Census n) (es : List (Lib.Hyper.Edge Bool))
    (todo : List (Lib.Hyper.Edge Bool)) (st : Lib.Hyper.St Bool) : Prop :=
  ∀ e, e ∈ es → EdgeWell C e → edgeContrib e st = true →
    execTruth st.value (Lib.Hyper.nqKey e.head) = true ∨ Pending st e ∨ e ∈ todo

theorem edgeContrib_eq_premKeys_all (e : Lib.Hyper.Edge Bool) (st : Lib.Hyper.St Bool)
    (hw : e.w = true) :
    edgeContrib e st = (premKeys e).all (fun k => execTruth st.value k) := by
  unfold edgeContrib premKeys boolSemiring
  rw [hw, foldTimes_bool]
  rfl

theorem truth_applyOne_infl {n : Nat} (C : Census n) (g : Lib.Hyper.Edge Bool)
    (st : Lib.Hyper.St Bool) (well : EdgeWell C g) (cover : TruthVisible st)
    (q : String) (hq : execTruth st.value q = true) :
    execTruth (applyOneSt g st).value q = true := by
  rw [applyOne_value C g st well cover q]
  simp [hq]

theorem edgeContrib_applyOne_infl {n : Nat} (C : Census n) (g e : Lib.Hyper.Edge Bool)
    (st : Lib.Hyper.St Bool) (wellg : EdgeWell C g) (cover : TruthVisible st)
    (hwe : e.w = true) (hc : edgeContrib e st = true) :
    edgeContrib e (applyOneSt g st) = true := by
  rw [edgeContrib_eq_premKeys_all e st hwe] at hc
  rw [edgeContrib_eq_premKeys_all e (applyOneSt g st) hwe]
  apply List.all_eq_true.mpr
  intro k hk
  exact truth_applyOne_infl C g st wellg cover k (List.all_eq_true.mp hc k hk)

theorem pending_applyOne_infl {n : Nat} (C : Census n) (g e : Lib.Hyper.Edge Bool)
    (st : Lib.Hyper.St Bool) (wellg : EdgeWell C g) (cover : TruthVisible st)
    (hp : Pending st e) : Pending (applyOneSt g st) e := by
  obtain ⟨k, hkps, hktrue, hkwork⟩ := hp
  exact ⟨k, hkps, truth_applyOne_infl C g st wellg cover k hktrue,
    work_mem_applyOne g st k hkwork⟩

theorem applyOne_head_true_of_contrib {n : Nat} (C : Census n) (g : Lib.Hyper.Edge Bool)
    (st : Lib.Hyper.St Bool) (well : EdgeWell C g) (cover : TruthVisible st)
    (hc : edgeContrib g st = true) :
    execTruth (applyOneSt g st).value (Lib.Hyper.nqKey g.head) = true := by
  rw [applyOne_value C g st well cover (Lib.Hyper.nqKey g.head)]
  simp [hc]

theorem exists_key_false_of_all_false {val : String → Bool} :
    ∀ ps : List String, ps.all val = false → ∃ k, k ∈ ps ∧ val k = false := by
  intro ps
  induction ps with
  | nil =>
      intro h
      cases h
  | cons p ps ih =>
      intro h
      change (val p && ps.all val) = false at h
      cases hp : val p
      · exact ⟨p, List.mem_cons_self p ps, hp⟩
      · rw [hp] at h
        change ps.all val = false at h
        obtain ⟨k, hk, hv⟩ := ih h
        exact ⟨k, List.mem_cons_of_mem p hk, hv⟩


theorem edgeChanged_of_old_false_contrib_true {n : Nat} (C : Census n)
    (g : Lib.Hyper.Edge Bool) (st : Lib.Hyper.St Bool)
    (well : EdgeWell C g) (cover : TruthVisible st)
    (hold : edgeOld g st = false) (hc : edgeContrib g st = true) :
    edgeChanged g st = true := by
  have hjust : edgeJust g st = true :=
    truthVisible_edgeJust C g st well cover hc
  have holdE : edgeOld g st = false := hold
  have hnew : edgeNew g st = true := by
    unfold edgeNew
    rw [holdE, hc]
    rfl
  unfold edgeChanged
  rw [hjust, holdE, hnew]
  rfl

theorem pending_of_contrib_activation {n : Nat} (C : Census n)
    (g e : Lib.Hyper.Edge Bool) (st : Lib.Hyper.St Bool)
    (wellg : EdgeWell C g) (cover : TruthVisible st) (inv : QueueInv st)
    (hwe : e.w = true)
    (hbefore : edgeContrib e st = false)
    (hafter : edgeContrib e (applyOneSt g st) = true) :
    Pending (applyOneSt g st) e := by
  rw [edgeContrib_eq_premKeys_all e st hwe] at hbefore
  rw [edgeContrib_eq_premKeys_all e (applyOneSt g st) hwe] at hafter
  obtain ⟨k, hkps, hkfalse⟩ := exists_key_false_of_all_false _ hbefore
  have hktrue : execTruth (applyOneSt g st).value k = true :=
    List.all_eq_true.mp hafter k hkps
  have hpoint := applyOne_value C g st wellg cover k
  rw [hkfalse] at hpoint
  rw [hktrue] at hpoint
  let hkG := Lib.Hyper.nqKey g.head
  have htrigger : (decide (k = hkG) && edgeContrib g st) = true := by
    have hs := hpoint.symm
    simpa [hkG] using hs
  rw [Bool.and_eq_true] at htrigger
  have hkeq : k = hkG := of_decide_eq_true htrigger.1
  have hkeq' : k = Lib.Hyper.nqKey g.head := hkeq
  have hgcontrib : edgeContrib g st = true := htrigger.2
  have hold : edgeOld g st = false := by
    unfold edgeOld
    change weightAt false st.value (Lib.Hyper.nqKey g.head) = false
    rw [← hkeq']
    exact hkfalse
  have hgchanged : edgeChanged g st = true :=
    edgeChanged_of_old_false_contrib_true C g st wellg cover hold hgcontrib
  have hgwork : hkG ∈ (applyOneSt g st).work :=
    changed_head_mem_work_applyOne g st inv hgchanged
  exact ⟨k, hkps, hktrue, hkeq ▸ hgwork⟩


theorem popInv_applyOne {n : Nat} (C : Census n) (es : List (Lib.Hyper.Edge Bool))
    (g : Lib.Hyper.Edge Bool) (tail : List (Lib.Hyper.Edge Bool)) (st : Lib.Hyper.St Bool)
    (wellg : EdgeWell C g) (cover : TruthVisible st) (qinv : QueueInv st)
    (inv : PopInv C es (g :: tail) st) :
    PopInv C es tail (applyOneSt g st) := by
  intro e he welle hcafter
  by_cases hcbefore : edgeContrib e st = true
  · rcases inv e he welle hcbefore with hhead | hpending | htodo
    · exact Or.inl (truth_applyOne_infl C g st wellg cover _ hhead)
    · exact Or.inr (Or.inl (pending_applyOne_infl C g e st wellg cover hpending))
    · by_cases heg : e = g
      · subst g
        exact Or.inl (applyOne_head_true_of_contrib C e st welle cover hcbefore)
      · rcases List.mem_cons.mp htodo with heq | htail
        · exact False.elim (heg heq)
        · exact Or.inr (Or.inr htail)
  · have hbfalse : edgeContrib e st = false := Bool.of_not_eq_true hcbefore
    exact Or.inr (Or.inl (pending_of_contrib_activation C g e st wellg cover qinv
      welle.1 hbfalse hcafter))


theorem popInv_applyEdges_go {n : Nat} (C : Census n) (es : List (Lib.Hyper.Edge Bool)) :
    ∀ (batch : List (Lib.Hyper.Edge Bool)) (st st' : Lib.Hyper.St Bool),
      (∀ e ∈ batch, EdgeWell C e) →
      TruthVisible st → QueueInv st → PopInv C es batch st →
      Lib.Hyper.applyEdges.go boolSemiring sameBool batch st = Lib.Hyper.Cont.go st' →
      SatInv C es st' := by
  intro batch
  induction batch with
  | nil =>
      intro st st' _ cover qinv inv hres
      rw [Lib.Hyper.applyEdges.go.eq_1] at hres
      have hst : st = st' := Lib.Hyper.Cont.go.inj hres
      subst st'
      intro e he well hc
      rcases inv e he well hc with hhead | hpending | hempty
      · exact Or.inl hhead
      · exact Or.inr hpending
      · cases hempty
  | cons g tail ih =>
      intro st st' hbatch cover qinv inv hres
      by_cases hfuel : st.fuel ≤ 0
      · rw [Lib.Hyper.applyEdges.go.eq_2] at hres
        simp [hfuel] at hres
      · rw [applyEdges_go_cons g tail st hfuel] at hres
        have inv1 := popInv_applyOne C es g tail st (hbatch g (by simp)) cover qinv inv
        exact ih (applyOneSt g st) st'
          (by intro e he; exact hbatch e (by simp [he]))
          (truthVisible_applyOne g st cover)
          (queueInv_applyOne g st qinv)
          inv1 hres


def MemCompletePrem (m : Lib.Hyper.Mem Bool) : Prop :=
  ∀ key e, e ∈ m.edges → key ∈ premKeys e →
    e ∈ m.fetch.byPrem (Lib.Hyper.splitKey key)

theorem popInv_of_satInv {n : Nat} (C : Census n) (m : Lib.Hyper.Mem Bool)
    (key : String) (rest : List String) (st : Lib.Hyper.St Bool)
    (hwork : st.work = key :: rest)
    (complete : MemCompletePrem m)
    (sat : SatInv C m.edges st) :
    PopInv C m.edges (m.fetch.byPrem (Lib.Hyper.splitKey key))
      { st with work := rest, queued := Lib.Hyper.removeS key st.queued } := by
  intro e he well hc
  have hcpre : edgeContrib e st = true := hc
  rcases sat e he well hcpre with hhead | hpending
  · exact Or.inl hhead
  · obtain ⟨k, hkps, hktrue, hkwork⟩ := hpending
    by_cases hkk : k = key
    · subst k
      exact Or.inr (Or.inr (complete key e he hkps))
    · rw [hwork] at hkwork
      rcases List.mem_cons.mp hkwork with heq | hrest
      · exact False.elim (hkk heq)
      · exact Or.inr (Or.inl ⟨k, hkps, hktrue, hrest⟩)


theorem satInv_after_pop_batch {n : Nat} (C : Census n) (E : Round2.Hypergraph.Graph n)
    (m : Lib.Hyper.Mem Bool) (key : String) (rest : List String)
    (st mid : Lib.Hyper.St Bool)
    (hwork : st.work = key :: rest)
    (complete : MemCompletePrem m)
    (mwell : MemWell C E m)
    (cover : TruthVisible st) (qinv : QueueInv st) (sat : SatInv C m.edges st)
    (happ : Lib.Hyper.applyEdges boolSemiring sameBool
      (m.fetch.byPrem (Lib.Hyper.splitKey key))
      { st with work := rest, queued := Lib.Hyper.removeS key st.queued } = Lib.Hyper.Cont.go mid) :
    SatInv C m.edges mid := by
  let popSt : Lib.Hyper.St Bool :=
    { st with work := rest, queued := Lib.Hyper.removeS key st.queued }
  have popinv : PopInv C m.edges (m.fetch.byPrem (Lib.Hyper.splitKey key)) popSt :=
    popInv_of_satInv C m key rest st hwork complete sat
  have popcover : TruthVisible popSt := by
    intro k hk
    exact cover k hk
  have popqinv : QueueInv popSt :=
    queueInv_pop key rest st hwork qinv
  exact popInv_applyEdges_go C m.edges (m.fetch.byPrem (Lib.Hyper.splitKey key)) popSt mid
    (by intro e he; exact (mwell (Lib.Hyper.splitKey key) e he).1)
    popcover popqinv popinv happ

def ExecSaturated {n : Nat} (C : Census n) (es : List (Lib.Hyper.Edge Bool))
    (value : List (KV (Lib.Hyper.Cell Bool))) : Prop :=
  ∀ e, e ∈ es → EdgeWell C e →
    (premKeys e).all (fun k => execTruth value k) = true →
    execTruth value (Lib.Hyper.nqKey e.head) = true

theorem execSaturated_of_satInv_empty {n : Nat} (C : Census n)
    (es : List (Lib.Hyper.Edge Bool)) (st : Lib.Hyper.St Bool)
    (sat : SatInv C es st) (hempty : st.work = []) :
    ExecSaturated C es st.value := by
  intro e he well hc
  have hce : edgeContrib e st = true := by
    rw [edgeContrib_eq_premKeys_all e st well.1]
    exact hc
  rcases sat e he well hce with hhead | hpending
  · exact hhead
  · obtain ⟨k, hkps, hktrue, hkwork⟩ := hpending
    rw [hempty] at hkwork
    cases hkwork


theorem queueInv_applyEdges_go :
    ∀ (batch : List (Lib.Hyper.Edge Bool)) (st st' : Lib.Hyper.St Bool),
      Lib.Hyper.applyEdges.go boolSemiring sameBool batch st = Lib.Hyper.Cont.go st' →
      QueueInv st → QueueInv st' := by
  intro batch
  induction batch with
  | nil =>
      intro st st' hres inv
      rw [Lib.Hyper.applyEdges.go.eq_1] at hres
      have hst : st = st' := Lib.Hyper.Cont.go.inj hres
      subst st'
      exact inv
  | cons e et ih =>
      intro st st' hres inv
      by_cases hfuel : st.fuel ≤ 0
      · rw [Lib.Hyper.applyEdges.go.eq_2] at hres
        simp [hfuel] at hres
      · rw [applyEdges_go_cons e et st hfuel] at hres
        exact ih (applyOneSt e st) st' hres (queueInv_applyOne e st inv)

theorem run_loop_execSaturated {n : Nat} (C : Census n) (E : Round2.Hypergraph.Graph n)
    (m : Lib.Hyper.Mem Bool) (mwell : MemWell C E m) (complete : MemCompletePrem m) :
    ∀ (guard : Nat) (st : Lib.Hyper.St Bool) (p : Lib.Hyper.Pack Bool),
      TruthVisible st → QueueInv st → SatInv C m.edges st →
      Lib.Hyper.run.loop sameBool boolSemiring m guard st = Lib.Hyper.Ans.ok p →
      ExecSaturated C m.edges p.value := by
  intro guard
  induction guard with
  | zero =>
      intro st p cover qinv sat hres
      rw [Lib.Hyper.run.loop.eq_1] at hres
      cases hres
  | succ g ih =>
      intro st p cover qinv sat hres
      cases hwork : st.work with
      | nil =>
          rw [Lib.Hyper.run.loop.eq_2 sameBool boolSemiring m st (g+1) (by simp) hwork] at hres
          cases hres
          exact execSaturated_of_satInv_empty C m.edges st sat hwork
      | cons key rest =>
          rw [Lib.Hyper.run.loop.eq_3 sameBool boolSemiring m st g key rest hwork] at hres
          let popSt : Lib.Hyper.St Bool :=
            { st with work := rest, queued := Lib.Hyper.removeS key st.queued }
          cases happ : Lib.Hyper.applyEdges boolSemiring sameBool
            (m.fetch.byPrem (Lib.Hyper.splitKey key)) popSt with
          | stop mid =>
              simp [happ] at hres
          | go mid =>
              simp [happ] at hres
              have satmid : SatInv C m.edges mid :=
                satInv_after_pop_batch C E m key rest st mid hwork complete mwell cover qinv sat happ
              have popcover : TruthVisible popSt := by
                intro k hk
                exact cover k hk
              have covermid : TruthVisible mid :=
                truthVisible_applyEdges_go C (m.fetch.byPrem (Lib.Hyper.splitKey key)) popSt mid happ popcover
              have popqinv : QueueInv popSt := queueInv_pop key rest st hwork qinv
              have qinvmid : QueueInv mid :=
                queueInv_applyEdges_go (m.fetch.byPrem (Lib.Hyper.splitKey key)) popSt mid happ popqinv
              exact ih mid p covermid qinvmid satmid hres


def PremisesInWork (es : List (Lib.Hyper.Edge Bool)) (work : List String) : Prop :=
  ∀ e, e ∈ es → ∀ k, k ∈ premKeys e → k ∈ work

/-- Exact initial-work requirement for the seed pass.  A premise that is
still false will wake its dependent edge when it later becomes true; only a
premise already true at the initial state must already be present in the
worklist. -/
def TruePremisesInWork (es : List (Lib.Hyper.Edge Bool)) (st : Lib.Hyper.St Bool) : Prop :=
  ∀ e, e ∈ es → ∀ k, k ∈ premKeys e →
    execTruth st.value k = true → k ∈ st.work

def SeedComplete (m : Lib.Hyper.Mem Bool) : Prop :=
  ∀ e, e ∈ m.edges → premKeys e = [] → e ∈ m.seed

def SeedWell {n : Nat} (C : Census n) (E : Round2.Hypergraph.Graph n)
    (m : Lib.Hyper.Mem Bool) : Prop :=
  ∀ e, e ∈ m.seed → EdgeWell C e ∧ C.liftEdge e ∈ E

theorem popInv_initial_seed {n : Nat} (C : Census n) (m : Lib.Hyper.Mem Bool)
    (st : Lib.Hyper.St Bool)
    (premcover : TruePremisesInWork m.edges st)
    (seedcomplete : SeedComplete m) :
    PopInv C m.edges m.seed st := by
  intro e he well hc
  by_cases hprem : premKeys e = []
  · exact Or.inr (Or.inr (seedcomplete e he hprem))
  · rw [edgeContrib_eq_premKeys_all e st well.1] at hc
    cases hkeys : premKeys e with
    | nil => exact False.elim (hprem hkeys)
    | cons k ks =>
        have hkin : k ∈ premKeys e := by
          rw [hkeys]
          exact List.mem_cons_self k ks
        have hktrue : execTruth st.value k = true := List.all_eq_true.mp hc k hkin
        have hkwork : k ∈ st.work := premcover e he k hkin hktrue
        exact Or.inr (Or.inl ⟨k, hkin, hktrue, hkwork⟩)

theorem satInv_after_seeds {n : Nat} (C : Census n) (E : Round2.Hypergraph.Graph n)
    (m : Lib.Hyper.Mem Bool) (st st' : Lib.Hyper.St Bool)
    (seedwell : SeedWell C E m)
    (premcover : TruePremisesInWork m.edges st)
    (seedcomplete : SeedComplete m)
    (cover : TruthVisible st) (qinv : QueueInv st)
    (hseed : Lib.Hyper.applyEdges.go boolSemiring sameBool m.seed st = Lib.Hyper.Cont.go st') :
    SatInv C m.edges st' := by
  exact popInv_applyEdges_go C m.edges m.seed st st'
    (by intro e he; exact (seedwell e he).1)
    cover qinv (popInv_initial_seed C m st premcover seedcomplete) hseed


def EdgesWell {n : Nat} (C : Census n) (es : List (Lib.Hyper.Edge Bool)) : Prop :=
  ∀ e, e ∈ es → EdgeWell C e

theorem execSaturated_lift_edges {n : Nat} (C : Census n)
    (es : List (Lib.Hyper.Edge Bool)) (value : List (KV (Lib.Hyper.Cell Bool)))
    (edgeswell : EdgesWell C es) (sat : ExecSaturated C es value) :
    ∀ er ∈ es.map C.liftEdge,
      (∀ p ∈ er.prem, C.liftState value p = true) →
      C.liftState value er.head = true := by
  intro er her hp
  rcases List.mem_map.mp her with ⟨e, he, rfl⟩
  have well := edgeswell e he
  obtain ⟨hw, hcand, hhead, hprem⟩ := well
  have halllift : ((Lib.Hyper.uniquePrem e.prem).map C.liftNQ).all (C.liftState value) = true := by
    exact List.all_eq_true.mpr hp
  have hconv := C.prem_all_eq_liftState value (Lib.Hyper.uniquePrem e.prem) hprem
  have hallkeys : (premKeys e).all (fun k => execTruth value k) = true := by
    unfold premKeys
    rw [hconv]
    exact halllift
  have hheadexec : execTruth value (Lib.Hyper.nqKey e.head) = true :=
    sat e he ⟨hw, hcand, hhead, hprem⟩ hallkeys
  change C.liftState value (C.liftNQ e.head) = true
  rw [← C.execTruth_inCensus value e.head hhead]
  exact hheadexec

theorem run_loop_closure_liftGraph {n : Nat} (C : Census n) (m : Lib.Hyper.Mem Bool)
    (mwell : MemWell C (C.liftGraph m.edges) m)
    (complete : MemCompletePrem m)
    (edgeswell : EdgesWell C m.edges)
    (guard : Nat) (st : Lib.Hyper.St Bool) (p : Lib.Hyper.Pack Bool)
    (cover : TruthVisible st) (qinv : QueueInv st) (sat0 : SatInv C m.edges st)
    (hres : Lib.Hyper.run.loop sameBool boolSemiring m guard st = Lib.Hyper.Ans.ok p) :
    ∀ i, execTruth p.value (C.keyAt i) =
      Round2.Hypergraph.closure (C.liftGraph m.edges) (C.liftState st.value) i := by
  let E := C.liftGraph m.edges
  obtain ⟨sched, hsched⟩ := run_loop_simulate C E m mwell guard st p cover hres
  have satexec : ExecSaturated C m.edges p.value :=
    run_loop_execSaturated C E m mwell complete guard st p cover qinv sat0 hres
  have hstate : C.liftState p.value = Round2.Hypergraph.runSched E (C.liftState st.value) sched := by
    funext i
    exact hsched i
  have edgeclosed : ∀ er ∈ E,
      (∀ q ∈ er.prem, Round2.Hypergraph.runSched E (C.liftState st.value) sched q = true) →
      Round2.Hypergraph.runSched E (C.liftState st.value) sched er.head = true := by
    intro er her hp
    rw [← hstate] at hp ⊢
    exact execSaturated_lift_edges C m.edges p.value edgeswell satexec er her hp
  have hsat : Round2.Hypergraph.Saturated E (C.liftState st.value)
      (Round2.Hypergraph.runSched E (C.liftState st.value) sched) := by
    constructor
    · exact Round2.Hypergraph.run_infl E (C.liftState st.value) sched
    · exact edgeclosed
  have hclosure : Round2.Hypergraph.runSched E (C.liftState st.value) sched =
      Round2.Hypergraph.closure E (C.liftState st.value) :=
    Round2.Hypergraph.schedule_independence E (C.liftState st.value) sched hsat
  intro i
  calc execTruth p.value (C.keyAt i)
      = Round2.Hypergraph.runSched E (C.liftState st.value) sched i := hsched i
    _ = Round2.Hypergraph.closure E (C.liftState st.value) i := congrFun hclosure i


theorem closure_eq_of_infl_le_closure {n : Nat} (E : Round2.Hypergraph.Graph n)
    (b s : Round2.BVec n)
    (hb : Round2.Included b s)
    (hs : Round2.Included s (Round2.Hypergraph.closure E b)) :
    Round2.Hypergraph.closure E s = Round2.Hypergraph.closure E b := by
  apply Round2.included_antisymm
  · apply (Round2.Hypergraph.least_fixed_point E s).2
    constructor
    · exact hs
    · exact (Round2.Hypergraph.closure_closed E b).2
  · exact Round2.Hypergraph.closure_mono (fun _ h => h) hb

def hyperBase (base : List (KV (Lib.Hyper.Cell Bool))) : List (KV (Lib.Hyper.Cell Bool)) :=
  Lib.Hyper.collapse (Lib.OrderedMap.stableSortQ (fun p => p.k) base)

def startKeys (start : Lib.Hyper.Start) : List String :=
  Lib.Hyper.collapseS (List.map Lib.Hyper.nqKey (Lib.Hyper.startQs start))

def initialSt (base : List (KV (Lib.Hyper.Cell Bool))) (start : Lib.Hyper.Start) (fuel : Int) :
    Lib.Hyper.St Bool :=
  { value := hyperBase base
    order := []
    got := Lib.Hyper.keyList (hyperBase base)
    applied := 0
    fuel := fuel
    work := startKeys start
    queued := startKeys start }

theorem initialSt_queueInv (base : List (KV (Lib.Hyper.Cell Bool))) (start : Lib.Hyper.Start)
    (fuel : Int) : QueueInv (initialSt base start fuel) := by
  intro k
  rfl

theorem initialSt_expand (base : List (KV (Lib.Hyper.Cell Bool))) (start : Lib.Hyper.Start)
    (fuel : Int) :
    initialSt base start fuel =
      { value := Lib.Hyper.collapse (Lib.OrderedMap.stableSortQ (fun p => p.k) base)
        order := []
        got := Lib.Hyper.keyList (Lib.Hyper.collapse (Lib.OrderedMap.stableSortQ (fun p => p.k) base))
        applied := 0
        fuel := fuel
        work := Lib.Hyper.collapseS (List.map Lib.Hyper.nqKey (Lib.Hyper.startQs start))
        queued := Lib.Hyper.collapseS (List.map Lib.Hyper.nqKey (Lib.Hyper.startQs start)) } := rfl


theorem seeded_loop_closure_liftGraph {n : Nat} (C : Census n) (m : Lib.Hyper.Mem Bool)
    (mwell : MemWell C (C.liftGraph m.edges) m)
    (complete : MemCompletePrem m)
    (seedcomplete : SeedComplete m)
    (seedwell : SeedWell C (C.liftGraph m.edges) m)
    (edgeswell : EdgesWell C m.edges)
    (st0 st1 : Lib.Hyper.St Bool) (p : Lib.Hyper.Pack Bool) (guard : Nat)
    (premcover : TruePremisesInWork m.edges st0)
    (cover : TruthVisible st0) (qinv : QueueInv st0)
    (hseed : Lib.Hyper.applyEdges.go boolSemiring sameBool m.seed st0 = Lib.Hyper.Cont.go st1)
    (hloop : Lib.Hyper.run.loop sameBool boolSemiring m guard st1 = Lib.Hyper.Ans.ok p) :
    ∀ i, execTruth p.value (C.keyAt i) =
      Round2.Hypergraph.closure (C.liftGraph m.edges) (C.liftState st0.value) i := by
  let E := C.liftGraph m.edges
  have seedbatchwell : ∀ e ∈ m.seed, EdgeWell C e := by
    intro e he
    exact (seedwell e he).1
  have seedbatchmem : ∀ e ∈ m.seed, C.liftEdge e ∈ E := by
    intro e he
    exact (seedwell e he).2
  have seedsim := applyEdges_go_simulate C E m.seed st0 st1 seedbatchwell seedbatchmem cover hseed
  have hseedstate : C.liftState st1.value =
      Round2.Hypergraph.runSched E (C.liftState st0.value) (m.seed.map C.liftEdge) := by
    funext i
    exact seedsim i
  have hb : Round2.Included (C.liftState st0.value) (C.liftState st1.value) := by
    rw [hseedstate]
    exact Round2.Hypergraph.run_infl E (C.liftState st0.value) (m.seed.map C.liftEdge)
  have hs : Round2.Included (C.liftState st1.value)
      (Round2.Hypergraph.closure E (C.liftState st0.value)) := by
    rw [hseedstate]
    exact Round2.Hypergraph.run_le_closure E (C.liftState st0.value) (m.seed.map C.liftEdge)
  have hceq : Round2.Hypergraph.closure E (C.liftState st1.value) =
      Round2.Hypergraph.closure E (C.liftState st0.value) :=
    closure_eq_of_infl_le_closure E (C.liftState st0.value) (C.liftState st1.value) hb hs
  have sat1 : SatInv C m.edges st1 :=
    satInv_after_seeds C E m st0 st1 seedwell premcover seedcomplete cover qinv hseed
  have cover1 : TruthVisible st1 :=
    truthVisible_applyEdges_go C m.seed st0 st1 hseed cover
  have qinv1 : QueueInv st1 :=
    queueInv_applyEdges_go m.seed st0 st1 hseed qinv
  have hloopclosure := run_loop_closure_liftGraph C m mwell complete edgeswell guard st1 p
    cover1 qinv1 sat1 hloop
  intro i
  rw [hloopclosure i, hceq]


theorem run_roots_eq_loop_of_seed_go (stable : Bool) (m : Lib.Hyper.Mem Bool)
    (base : List (KV (Lib.Hyper.Cell Bool))) (roots : List Lib.Hyper.NQ) (fuel : Int)
    (st1 : Lib.Hyper.St Bool)
    (hfuel : ¬ fuel ≤ 0)
    (hcycle : (!stable && Lib.Hyper.meetsCycle m (startKeys (Lib.Hyper.Start.roots roots))) = false)
    (hseed : Lib.Hyper.applyEdges boolSemiring sameBool m.seed
      (initialSt base (Lib.Hyper.Start.roots roots) fuel) = Lib.Hyper.Cont.go st1) :
    Lib.Hyper.run sameBool boolSemiring stable m base (Lib.Hyper.Start.roots roots) fuel =
      Lib.Hyper.run.loop sameBool boolSemiring m
        (Lib.Hyper.guardOf fuel (startKeys (Lib.Hyper.Start.roots roots)).length) st1 := by
  have hncycle : ¬ ((!stable && Lib.Hyper.meetsCycle m
      (Lib.Hyper.collapseS (List.map Lib.Hyper.nqKey (Lib.Hyper.startQs (Lib.Hyper.Start.roots roots))))) = true) := by
    intro h
    have h0 : (!stable && Lib.Hyper.meetsCycle m (startKeys (Lib.Hyper.Start.roots roots))) = true := h
    rw [hcycle] at h0
    cases h0
  rw [Lib.Hyper.run.eq_def]
  rw [if_neg hfuel]
  rw [if_neg hncycle]
  have hseedraw := hseed
  rw [initialSt_expand] at hseedraw
  simp [Lib.Hyper.isRoots]
  rw [hseedraw]
  rfl


theorem run_roots_eq_refuse_of_seed_stop (stable : Bool) (m : Lib.Hyper.Mem Bool)
    (base : List (KV (Lib.Hyper.Cell Bool))) (roots : List Lib.Hyper.NQ) (fuel : Int)
    (st1 : Lib.Hyper.St Bool)
    (hfuel : ¬ fuel ≤ 0)
    (hcycle : (!stable && Lib.Hyper.meetsCycle m (startKeys (Lib.Hyper.Start.roots roots))) = false)
    (hseed : Lib.Hyper.applyEdges boolSemiring sameBool m.seed
      (initialSt base (Lib.Hyper.Start.roots roots) fuel) = Lib.Hyper.Cont.stop st1) :
    Lib.Hyper.run sameBool boolSemiring stable m base (Lib.Hyper.Start.roots roots) fuel =
      Lib.Hyper.Ans.refuse Lib.Hyper.fuelName (Lib.Hyper.packOf st1) := by
  have hncycle : ¬ ((!stable && Lib.Hyper.meetsCycle m
      (Lib.Hyper.collapseS (List.map Lib.Hyper.nqKey (Lib.Hyper.startQs (Lib.Hyper.Start.roots roots))))) = true) := by
    intro h
    have h0 : (!stable && Lib.Hyper.meetsCycle m (startKeys (Lib.Hyper.Start.roots roots))) = true := h
    rw [hcycle] at h0
    cases h0
  rw [Lib.Hyper.run.eq_def]
  rw [if_neg hfuel]
  rw [if_neg hncycle]
  have hseedraw := hseed
  rw [initialSt_expand] at hseedraw
  simp [Lib.Hyper.isRoots]
  rw [hseedraw]

theorem run_roots_closure_liftGraph {n : Nat} (C : Census n) (m : Lib.Hyper.Mem Bool)
    (stable : Bool) (base : List (KV (Lib.Hyper.Cell Bool))) (roots : List Lib.Hyper.NQ)
    (fuel : Int) (p : Lib.Hyper.Pack Bool)
    (hfuel : ¬ fuel ≤ 0)
    (hcycle : (!stable && Lib.Hyper.meetsCycle m (startKeys (Lib.Hyper.Start.roots roots))) = false)
    (mwell : MemWell C (C.liftGraph m.edges) m)
    (complete : MemCompletePrem m)
    (seedcomplete : SeedComplete m)
    (seedwell : SeedWell C (C.liftGraph m.edges) m)
    (edgeswell : EdgesWell C m.edges)
    (premcover : TruePremisesInWork m.edges (initialSt base (Lib.Hyper.Start.roots roots) fuel))
    (cover : TruthVisible (initialSt base (Lib.Hyper.Start.roots roots) fuel))
    (hres : Lib.Hyper.run sameBool boolSemiring stable m base (Lib.Hyper.Start.roots roots) fuel =
      Lib.Hyper.Ans.ok p) :
    ∀ i, execTruth p.value (C.keyAt i) =
      Round2.Hypergraph.closure (C.liftGraph m.edges)
        (C.liftState (initialSt base (Lib.Hyper.Start.roots roots) fuel).value) i := by
  let st0 := initialSt base (Lib.Hyper.Start.roots roots) fuel
  cases hseed : Lib.Hyper.applyEdges boolSemiring sameBool m.seed st0 with
  | stop st1 =>
      have hr := run_roots_eq_refuse_of_seed_stop stable m base roots fuel st1 hfuel hcycle hseed
      rw [hr] at hres
      cases hres
  | go st1 =>
      have hr := run_roots_eq_loop_of_seed_go stable m base roots fuel st1 hfuel hcycle hseed
      rw [hr] at hres
      exact seeded_loop_closure_liftGraph C m mwell complete seedcomplete seedwell edgeswell
        st0 st1 p (Lib.Hyper.guardOf fuel (startKeys (Lib.Hyper.Start.roots roots)).length)
        premcover cover (initialSt_queueInv base (Lib.Hyper.Start.roots roots) fuel)
        hseed hres



/-- Edges that can be reached by a delta worklist: only edges with at least
one unique premise.  This is the same filter as production `deriveRun` uses
for `Start.delta`. -/
def deltaEdges (es : List (Lib.Hyper.Edge Bool)) : List (Lib.Hyper.Edge Bool) :=
  es.filter fun e => !(Lib.Hyper.uniquePrem e.prem).isEmpty

/-- Ghost memory used only by the proof: the executable fetch index is kept
exactly, while the edge census is restricted to the delta-reachable graph. -/
def deltaMem (m : Lib.Hyper.Mem Bool) : Lib.Hyper.Mem Bool :=
  { m with edges := deltaEdges m.edges }

theorem run_loop_eq_of_fetch_eq (m1 m2 : Lib.Hyper.Mem Bool)
    (h : m1.fetch = m2.fetch) :
    ∀ (guard : Nat) (st : Lib.Hyper.St Bool),
      Lib.Hyper.run.loop sameBool boolSemiring m1 guard st =
        Lib.Hyper.run.loop sameBool boolSemiring m2 guard st := by
  intro guard
  induction guard with
  | zero =>
      intro st
      rw [Lib.Hyper.run.loop.eq_1 sameBool boolSemiring m1 st]
      rw [Lib.Hyper.run.loop.eq_1 sameBool boolSemiring m2 st]
  | succ g ih =>
      intro st
      cases hwork : st.work with
      | nil =>
          rw [Lib.Hyper.run.loop.eq_2 sameBool boolSemiring m1 st (g + 1) (by simp) hwork]
          rw [Lib.Hyper.run.loop.eq_2 sameBool boolSemiring m2 st (g + 1) (by simp) hwork]
      | cons key rest =>
          rw [Lib.Hyper.run.loop.eq_3 sameBool boolSemiring m1 st g key rest hwork]
          rw [Lib.Hyper.run.loop.eq_3 sameBool boolSemiring m2 st g key rest hwork]
          rw [h]
          cases happ : Lib.Hyper.applyEdges boolSemiring sameBool
              (m2.fetch.byPrem (Lib.Hyper.splitKey key))
              { st with work := rest, queued := Lib.Hyper.removeS key st.queued } with
          | stop mid =>
              rfl
          | go mid =>
              exact ih mid

theorem deltaMem_run_loop_eq (m : Lib.Hyper.Mem Bool) :
    ∀ (guard : Nat) (st : Lib.Hyper.St Bool),
      Lib.Hyper.run.loop sameBool boolSemiring m guard st =
        Lib.Hyper.run.loop sameBool boolSemiring (deltaMem m) guard st := by
  exact run_loop_eq_of_fetch_eq m (deltaMem m) rfl

theorem run_delta_eq_loop (m : Lib.Hyper.Mem Bool)
    (base : List (KV (Lib.Hyper.Cell Bool))) (deltas : List Lib.Hyper.NQ) (fuel : Int)
    (hfuel : ¬ fuel ≤ 0) :
    Lib.Hyper.run sameBool boolSemiring true m base (Lib.Hyper.Start.delta deltas) fuel =
      Lib.Hyper.run.loop sameBool boolSemiring m
        (Lib.Hyper.guardOf fuel (startKeys (Lib.Hyper.Start.delta deltas)).length)
        (initialSt base (Lib.Hyper.Start.delta deltas) fuel) := by
  rw [Lib.Hyper.run.eq_def]
  rw [if_neg hfuel]
  simp [Lib.Hyper.isRoots]
  rw [initialSt_expand]
  unfold startKeys
  rfl

theorem premKeys_ne_nil_of_mem_deltaEdges (e : Lib.Hyper.Edge Bool)
    (es : List (Lib.Hyper.Edge Bool)) (he : e ∈ deltaEdges es) :
    premKeys e ≠ [] := by
  have hpred : (!(Lib.Hyper.uniquePrem e.prem).isEmpty) = true :=
    (List.mem_filter.mp he).2
  have hupne : Lib.Hyper.uniquePrem e.prem ≠ [] := by
    cases hb : (Lib.Hyper.uniquePrem e.prem).isEmpty with
    | true =>
        rw [hb] at hpred
        cases hpred
    | false =>
        exact List.isEmpty_eq_false.mp hb
  intro hnil
  apply hupne
  cases hup : Lib.Hyper.uniquePrem e.prem with
  | nil => rfl
  | cons x xs =>
      unfold premKeys at hnil
      rw [hup] at hnil
      simp at hnil

/-- At a delta start there is no seed pass, but every delta-reachable edge
has a nonempty premise list.  If its contribution is already true, the exact
initial-work invariant therefore puts one true premise in the worklist. -/
theorem satInv_initial_of_truePremises {n : Nat} (C : Census n)
    (es : List (Lib.Hyper.Edge Bool)) (st : Lib.Hyper.St Bool)
    (hnonempty : ∀ e ∈ es, premKeys e ≠ [])
    (premcover : TruePremisesInWork es st) :
    SatInv C es st := by
  intro e he well hc
  rw [edgeContrib_eq_premKeys_all e st well.1] at hc
  cases hkeys : premKeys e with
  | nil =>
      exact False.elim (hnonempty e he hkeys)
  | cons k ks =>
      have hkin : k ∈ premKeys e := by
        rw [hkeys]
        exact List.mem_cons_self k ks
      have hktrue : execTruth st.value k = true := List.all_eq_true.mp hc k hkin
      have hkwork : k ∈ st.work := premcover e he k hkin hktrue
      exact Or.inr ⟨k, hkin, hktrue, hkwork⟩

/-- Generic refinement theorem for the incremental `Start.delta` entry at
`stable = true`.  The mathematical graph is exactly the nonempty-premise
subgraph: zero-premise seed edges are deliberately not re-fired by a delta
run.  Positive fuel and a successful executable run remain hypotheses. -/
theorem run_delta_closure_liftGraph {n : Nat} (C : Census n) (m : Lib.Hyper.Mem Bool)
    (base : List (KV (Lib.Hyper.Cell Bool))) (deltas : List Lib.Hyper.NQ)
    (fuel : Int) (p : Lib.Hyper.Pack Bool)
    (hfuel : ¬ fuel ≤ 0)
    (mwell : MemWell C (C.liftGraph (deltaEdges m.edges)) (deltaMem m))
    (complete : MemCompletePrem (deltaMem m))
    (edgeswell : EdgesWell C (deltaEdges m.edges))
    (premcover : TruePremisesInWork (deltaEdges m.edges)
      (initialSt base (Lib.Hyper.Start.delta deltas) fuel))
    (cover : TruthVisible (initialSt base (Lib.Hyper.Start.delta deltas) fuel))
    (hres : Lib.Hyper.run sameBool boolSemiring true m base (Lib.Hyper.Start.delta deltas) fuel =
      Lib.Hyper.Ans.ok p) :
    ∀ i, execTruth p.value (C.keyAt i) =
      Round2.Hypergraph.closure (C.liftGraph (deltaEdges m.edges))
        (C.liftState (initialSt base (Lib.Hyper.Start.delta deltas) fuel).value) i := by
  let st0 := initialSt base (Lib.Hyper.Start.delta deltas) fuel
  let guard := Lib.Hyper.guardOf fuel (startKeys (Lib.Hyper.Start.delta deltas)).length
  have hr := run_delta_eq_loop m base deltas fuel hfuel
  rw [hr] at hres
  have hloopdelta : Lib.Hyper.run.loop sameBool boolSemiring (deltaMem m) guard st0 =
      Lib.Hyper.Ans.ok p := by
    rw [← deltaMem_run_loop_eq m guard st0]
    exact hres
  have hnonempty : ∀ e ∈ (deltaMem m).edges, premKeys e ≠ [] := by
    intro e he
    exact premKeys_ne_nil_of_mem_deltaEdges e m.edges he
  have sat0 : SatInv C (deltaMem m).edges st0 :=
    satInv_initial_of_truePremises C (deltaMem m).edges st0 hnonempty premcover
  exact run_loop_closure_liftGraph C (deltaMem m) mwell complete edgeswell guard st0 p
    cover (initialSt_queueInv base (Lib.Hyper.Start.delta deltas) fuel) sat0 hloopdelta


/-- Direct `SatInv` form of the delta refinement theorem.  This is the correct
incremental input invariant: an already enabled edge is either already
satisfied at its head, or at least one true premise is awake.  The stronger
`TruePremisesInWork` condition is sufficient for a cold start but is not an
invariant of saturated continuation states. -/
theorem run_delta_closure_liftGraph_sat {n : Nat} (C : Census n) (m : Lib.Hyper.Mem Bool)
    (base : List (KV (Lib.Hyper.Cell Bool))) (deltas : List Lib.Hyper.NQ)
    (fuel : Int) (p : Lib.Hyper.Pack Bool)
    (hfuel : ¬ fuel ≤ 0)
    (mwell : MemWell C (C.liftGraph (deltaEdges m.edges)) (deltaMem m))
    (complete : MemCompletePrem (deltaMem m))
    (edgeswell : EdgesWell C (deltaEdges m.edges))
    (sat0 : SatInv C (deltaEdges m.edges)
      (initialSt base (Lib.Hyper.Start.delta deltas) fuel))
    (cover : TruthVisible (initialSt base (Lib.Hyper.Start.delta deltas) fuel))
    (hres : Lib.Hyper.run sameBool boolSemiring true m base (Lib.Hyper.Start.delta deltas) fuel =
      Lib.Hyper.Ans.ok p) :
    ∀ i, execTruth p.value (C.keyAt i) =
      Round2.Hypergraph.closure (C.liftGraph (deltaEdges m.edges))
        (C.liftState (initialSt base (Lib.Hyper.Start.delta deltas) fuel).value) i := by
  let st0 := initialSt base (Lib.Hyper.Start.delta deltas) fuel
  let guard := Lib.Hyper.guardOf fuel (startKeys (Lib.Hyper.Start.delta deltas)).length
  have hr := run_delta_eq_loop m base deltas fuel hfuel
  rw [hr] at hres
  have hloopdelta : Lib.Hyper.run.loop sameBool boolSemiring (deltaMem m) guard st0 =
      Lib.Hyper.Ans.ok p := by
    rw [← deltaMem_run_loop_eq m guard st0]
    exact hres
  exact run_loop_closure_liftGraph C (deltaMem m) mwell complete edgeswell guard st0 p
    cover (initialSt_queueInv base (Lib.Hyper.Start.delta deltas) fuel) sat0 hloopdelta

/-- Insert-only continuation form of delta refinement.  If the executable
initial state is exactly the cached closure of the old graph union any new
base facts, the delta-run closure is the full recomputation closure of the
new graph.  This is the Boolean Horn semi-naive shape already proved in
`Round2.Hypergraph.insert_only_continuation`. -/
theorem run_delta_closure_insert_only_liftGraph_sat {n : Nat} (C : Census n)
    (m : Lib.Hyper.Mem Bool) (base : List (KV (Lib.Hyper.Cell Bool)))
    (deltas : List Lib.Hyper.NQ) (fuel : Int) (p : Lib.Hyper.Pack Bool)
    (oldGraph : Round2.Hypergraph.Graph n) (oldBase newBase : Round2.BVec n)
    (hfuel : ¬ fuel ≤ 0)
    (mwell : MemWell C (C.liftGraph (deltaEdges m.edges)) (deltaMem m))
    (complete : MemCompletePrem (deltaMem m))
    (edgeswell : EdgesWell C (deltaEdges m.edges))
    (sat0 : SatInv C (deltaEdges m.edges)
      (initialSt base (Lib.Hyper.Start.delta deltas) fuel))
    (cover : TruthVisible (initialSt base (Lib.Hyper.Start.delta deltas) fuel))
    (hsubgraph : ∀ e ∈ oldGraph, e ∈ C.liftGraph (deltaEdges m.edges))
    (hbases : Round2.Included oldBase newBase)
    (hinitial : C.liftState (initialSt base (Lib.Hyper.Start.delta deltas) fuel).value =
      Round2.Hypergraph.union (Round2.Hypergraph.closure oldGraph oldBase) newBase)
    (hres : Lib.Hyper.run sameBool boolSemiring true m base (Lib.Hyper.Start.delta deltas) fuel =
      Lib.Hyper.Ans.ok p) :
    ∀ i, execTruth p.value (C.keyAt i) =
      Round2.Hypergraph.closure (C.liftGraph (deltaEdges m.edges)) newBase i := by
  intro i
  have hout := run_delta_closure_liftGraph_sat C m base deltas fuel p hfuel
    mwell complete edgeswell sat0 cover hres i
  rw [hinitial] at hout
  rw [Round2.Hypergraph.insert_only_continuation oldGraph
    (C.liftGraph (deltaEdges m.edges)) oldBase newBase hsubgraph hbases] at hout
  exact hout



namespace BuildProof


open Lib.OrderedMap
open Lib.Hyper

def keyLE {α : Type} (key : α → String) (a b : α) : Bool :=
  decide (key a ≤ key b)

theorem keyLE_eq_not_lt {α : Type} (key : α → String) (a b : α) :
    keyLE key a b = true ↔ ¬ key b < key a := by
  constructor
  · intro h
    exact of_decide_eq_true h
  · intro h
    exact decide_eq_true h

theorem revAppend_cons_shift {α : Type} (x : α) (acc ys : List α) :
    Lib.OrderedMap.revAppend (x :: acc) ys = Lib.OrderedMap.revAppend acc (x :: ys) := by
  rw [Lib.OrderedMap.revAppend.eq_2]

theorem mergeByKey_go_eq_core_at {α : Type} (key : α → String) :
    ∀ xs ys : List α, ∀ le : α → α → Bool, ∀ acc : List α,
      le = keyLE key →
      Lib.OrderedMap.mergeByKey.go key acc xs ys =
        Lib.OrderedMap.revAppend acc (List.merge xs ys le) := by
  intro xs ys le
  induction xs, ys, le using List.merge.induct with
  | case1 le ys =>
      intro acc hle
      rw [Lib.OrderedMap.mergeByKey.go.eq_1, List.merge.eq_1]
  | case2 le xs hne =>
      intro acc hle
      rw [Lib.OrderedMap.mergeByKey.go.eq_2 key acc xs hne, List.merge.eq_2 xs le hne]
  | case3 le x xs y ys hxy ih =>
      intro acc hle
      subst hle
      have hnot : ¬ key y < key x := (keyLE_eq_not_lt key x y).mp hxy
      rw [Lib.OrderedMap.mergeByKey.go.eq_3]
      rw [if_neg hnot]
      rw [ih (x :: acc) rfl]
      rw [List.merge.eq_3]
      rw [if_pos hxy]
      exact revAppend_cons_shift x acc (List.merge xs (y :: ys) (keyLE key))
  | case4 le x xs y ys hxy ih =>
      intro acc hle
      subst hle
      have hlt : key y < key x := by
        rcases string_lt_trichotomy (key y) (key x) with hlt | heq | hgt
        · exact hlt
        · have hnlt : ¬ key y < key x := by
            intro h
            rw [heq] at h
            exact String.lt_irrefl (key x) h
          exact False.elim (hxy ((keyLE_eq_not_lt key x y).mpr hnlt))
        · have hnlt : ¬ key y < key x := string_lt_asymm hgt
          exact False.elim (hxy ((keyLE_eq_not_lt key x y).mpr hnlt))
      rw [Lib.OrderedMap.mergeByKey.go.eq_3]
      rw [if_pos hlt]
      rw [ih (y :: acc) rfl]
      rw [List.merge.eq_3]
      rw [if_neg hxy]
      exact revAppend_cons_shift y acc (List.merge (x :: xs) ys (keyLE key))

theorem mergeByKey_go_eq_core {α : Type} (key : α → String) (xs ys acc : List α) :
    Lib.OrderedMap.mergeByKey.go key acc xs ys =
      Lib.OrderedMap.revAppend acc (List.merge xs ys (keyLE key)) :=
  mergeByKey_go_eq_core_at key xs ys (keyLE key) acc rfl

theorem mergeByKey_eq_core {α : Type} (key : α → String) (xs ys : List α) :
    Lib.OrderedMap.mergeByKey key xs ys = List.merge xs ys (keyLE key) := by
  rw [Lib.OrderedMap.mergeByKey.eq_1]
  exact mergeByKey_go_eq_core key xs ys []


theorem string_le_trans {a b c : String} : a ≤ b → b ≤ c → a ≤ c := by
  intro hab hbc hca
  rcases string_lt_trichotomy a b with hltab | heqab | hgtab
  · rcases string_lt_trichotomy b c with hltbc | heqbc | hgtbc
    · exact string_lt_asymm (string_lt_trans hltab hltbc) hca
    · subst c
      exact hab hca
    · exact hbc hgtbc
  · subst b
    exact hbc hca
  · exact hab hgtab

theorem keyLE_trans {α : Type} (key : α → String) (a b c : α) :
    keyLE key a b = true → keyLE key b c = true → keyLE key a c = true := by
  intro hab hbc
  have hab' : key a ≤ key b := of_decide_eq_true hab
  have hbc' : key b ≤ key c := of_decide_eq_true hbc
  exact decide_eq_true (string_le_trans hab' hbc')

theorem keyLE_total {α : Type} (key : α → String) (a b : α) :
    (keyLE key a b || keyLE key b a) = true := by
  rcases string_lt_trichotomy (key a) (key b) with hlt | heq | hgt
  · have hba : ¬ key b < key a := string_lt_asymm hlt
    have ha : keyLE key a b = true := decide_eq_true hba
    rw [ha]
    rfl
  · have hba : ¬ key b < key a := by
      intro h
      rw [heq] at h
      exact String.lt_irrefl (key b) h
    have ha : keyLE key a b = true := decide_eq_true hba
    rw [ha]
    rfl
  · have hab : ¬ key a < key b := string_lt_asymm hgt
    have hb : keyLE key b a = true := decide_eq_true hab
    rw [hb]
    exact Bool.or_true _

theorem stableSort_sort_perm {α : Type} (key : α → String) :
    ∀ (fuel : Nat) (ys : List α), (Lib.OrderedMap.stableSortQ.sort key fuel ys).Perm ys := by
  intro fuel ys
  induction fuel, ys using (Lib.OrderedMap.stableSortQ.sort.induct key) with
  | case1 ys =>
      rw [Lib.OrderedMap.stableSortQ.sort.eq_1]
  | case2 fuel hne =>
      rw [Lib.OrderedMap.stableSortQ.sort.eq_2 key fuel hne]
  | case3 fuel head hne =>
      rw [Lib.OrderedMap.stableSortQ.sort.eq_3 key fuel head hne]
  | case4 fuel ys hne hns n parts ih1 ih2 =>
      rw [Lib.OrderedMap.stableSortQ.sort.eq_4 key ys fuel hne hns]
      rw [mergeByKey_eq_core]
      exact (List.merge_perm_append (keyLE key)).trans
        ((ih1.append ih2).trans (by
          change (List.take n ys ++ List.drop n ys).Perm ys
          rw [List.take_append_drop]))

theorem pairwise_nil_or_singleton {α : Type} (R : α → α → Prop) :
    ∀ xs : List α, xs.length ≤ 1 → List.Pairwise R xs
  | [], _ => List.Pairwise.nil
  | [_], _ => List.Pairwise.cons (fun _ h => False.elim (List.not_mem_nil _ h)) List.Pairwise.nil
  | _ :: _ :: _, h => by
      simp at h

theorem stableSort_sort_sorted_aux {α : Type} (key : α → String) :
    ∀ (fuel : Nat) (ys : List α), ys.length ≤ fuel + 1 →
      List.Pairwise (fun a b => keyLE key a b = true)
        (Lib.OrderedMap.stableSortQ.sort key fuel ys) := by
  intro fuel ys
  induction fuel, ys using (Lib.OrderedMap.stableSortQ.sort.induct key) with
  | case1 ys =>
      intro hbound
      rw [Lib.OrderedMap.stableSortQ.sort.eq_1]
      exact pairwise_nil_or_singleton _ ys hbound
  | case2 fuel hne =>
      intro hbound
      rw [Lib.OrderedMap.stableSortQ.sort.eq_2 key fuel hne]
      exact List.Pairwise.nil
  | case3 fuel head hne =>
      intro hbound
      rw [Lib.OrderedMap.stableSortQ.sort.eq_3 key fuel head hne]
      exact pairwise_nil_or_singleton _ [head] (by simp)
  | case4 fuel ys hne hns n parts ih1 ih2 =>
      intro hbound
      rw [Lib.OrderedMap.stableSortQ.sort.eq_4 key ys fuel hne hns]
      rw [mergeByKey_eq_core]
      apply List.sorted_merge (keyLE_trans key) (keyLE_total key)
      · apply ih1
        change (List.take n ys).length ≤ fuel + 1
        rw [List.length_take]
        have hl : 2 ≤ ys.length := by
          cases ys with
          | nil => exact False.elim (hne rfl)
          | cons a ys1 =>
            cases ys1 with
            | nil => exact False.elim (hns a rfl)
            | cons b ys2 => simp
        omega
      · apply ih2
        change (List.drop n ys).length ≤ fuel + 1
        rw [List.length_drop]
        have hl : 2 ≤ ys.length := by
          cases ys with
          | nil => exact False.elim (hne rfl)
          | cons a ys1 =>
            cases ys1 with
            | nil => exact False.elim (hns a rfl)
            | cons b ys2 => simp
        omega

theorem stableSortQ_perm_keys {α : Type} (key : α → String) (xs : List α) :
    (Lib.OrderedMap.stableSortQ key xs).Perm xs := by
  rw [Lib.OrderedMap.stableSortQ.eq_1]
  exact stableSort_sort_perm key xs.length xs

theorem stableSortQ_sorted_keys {α : Type} (key : α → String) (xs : List α) :
    List.Pairwise (fun a b => keyLE key a b = true)
      (Lib.OrderedMap.stableSortQ key xs) := by
  rw [Lib.OrderedMap.stableSortQ.eq_1]
  exact stableSort_sort_sorted_aux key xs.length xs (by omega)



theorem mem_revAppend {α : Type} (x : α) :
    ∀ acc ys : List α, x ∈ Lib.OrderedMap.revAppend acc ys ↔ x ∈ acc ∨ x ∈ ys
  | [], ys => by
      rw [Lib.OrderedMap.revAppend.eq_1]
      simp
  | a :: acc, ys => by
      rw [Lib.OrderedMap.revAppend.eq_2]
      rw [mem_revAppend x acc (a :: ys)]
      constructor
      · intro h
        rcases h with hacc | hy
        · exact Or.inl (List.mem_cons_of_mem a hacc)
        · rcases List.mem_cons.mp hy with heq | hys
          · exact Or.inl (heq ▸ List.mem_cons_self a acc)
          · exact Or.inr hys
      · intro h
        rcases h with hacc | hys
        · rcases List.mem_cons.mp hacc with heq | hacc2
          · exact Or.inr (heq ▸ List.mem_cons_self a ys)
          · exact Or.inl hacc2
        · exact Or.inr (List.mem_cons_of_mem a hys)

theorem mem_reverse {α : Type} (x : α) (xs : List α) :
    x ∈ Lib.OrderedMap.reverse xs ↔ x ∈ xs := by
  unfold Lib.OrderedMap.reverse
  rw [mem_revAppend]
  simp

def RowSource {α : Type} (all : List (KV (List α))) (k : String) (e : α) : Prop :=
  ∃ row, row ∈ all ∧ row.k = k ∧ e ∈ row.v

def RowsSound {α : Type} (all rows : List (KV (List α))) : Prop :=
  ∀ row, row ∈ rows → ∀ e, e ∈ row.v → RowSource all row.k e

theorem rowsSound_nil {α : Type} (all : List (KV (List α))) : RowsSound all [] := by
  intro row hrow
  exact False.elim (List.not_mem_nil _ hrow)

theorem rowsSound_cons {α : Type} (all : List (KV (List α))) (x : KV (List α)) (xs : List (KV (List α))) :
    RowsSound all (x :: xs) → RowsSound all xs := by
  intro h row hrow e he
  exact h row (List.mem_cons_of_mem x hrow) e he

theorem group_go_sound {α : Type} (all : List (KV (List α))) :
    ∀ (started : Bool) (curK : String) (curV : List α)
      (acc ys : List (KV (List α))),
      RowsSound all acc →
      (∀ e, e ∈ curV → RowSource all curK e) →
      (∀ y, y ∈ ys → y ∈ all) →
      RowsSound all (Lib.Hyper.group.go started curK curV acc ys) := by
  intro started curK curV acc ys
  induction started, curK, curV, acc, ys using Lib.Hyper.group.go.induct with
  | case1 curK curV acc =>
      intro hacc hcur hsub
      rw [Lib.Hyper.group.go.eq_1]
      rw [if_pos rfl]
      intro row hrow e he
      rw [mem_revAppend] at hrow
      rcases hrow with haccrow | hlast
      · exact hacc row haccrow e he
      · have hroweq : row = { k := curK, v := Lib.OrderedMap.reverse curV } := by
          rcases List.mem_singleton.mp hlast with h
          exact h
        subst row
        rw [mem_reverse] at he
        exact hcur e he
  | case2 started curK curV acc hnot =>
      intro hacc hcur hsub
      rw [Lib.Hyper.group.go.eq_1]
      rw [if_neg hnot]
      intro row hrow e he
      rw [mem_reverse] at hrow
      exact hacc row hrow e he
  | case3 started curK curV acc y yt hsame ih =>
      intro hacc hcur hsub
      rw [Lib.Hyper.group.go.eq_2]
      rw [if_pos hsame]
      apply ih hacc
      · intro e he
        rw [mem_revAppend] at he
        rcases he with hyv | hcurv
        · exact ⟨y, hsub y (List.mem_cons_self y yt), by
            have hkbeq : (y.k == curK) = true := by
              have h := Bool.and_eq_true_iff.mp hsame
              exact h.2
            exact beq_iff_eq.mp hkbeq, hyv⟩
        · exact hcur e hcurv
      · intro z hz
        exact hsub z (List.mem_cons_of_mem y hz)
  | case4 started curK curV acc y yt hdiff acc1 ih =>
      intro hacc hcur hsub
      rw [Lib.Hyper.group.go.eq_2]
      rw [if_neg hdiff]
      apply ih
      · intro row hrow e he
        by_cases hstarted : started = true
        · change row ∈ (if h : started = true then { k := curK, v := Lib.OrderedMap.reverse curV } :: acc else acc) at hrow
          rw [dif_pos hstarted] at hrow
          rcases List.mem_cons.mp hrow with heq | haccrow
          · subst row
            rw [mem_reverse] at he
            exact hcur e he
          · exact hacc row haccrow e he
        · change row ∈ (if h : started = true then { k := curK, v := Lib.OrderedMap.reverse curV } :: acc else acc) at hrow
          rw [dif_neg hstarted] at hrow
          exact hacc row hrow e he
      · intro e he
        rw [mem_reverse] at he
        exact ⟨y, hsub y (List.mem_cons_self y yt), rfl, he⟩
      · intro z hz
        exact hsub z (List.mem_cons_of_mem y hz)

theorem group_sound {α : Type} (xs : List (KV (List α))) :
    RowsSound xs (Lib.Hyper.group xs) := by
  unfold Lib.Hyper.group
  apply group_go_sound
  · exact rowsSound_nil xs
  · intro e he
    exact False.elim (List.not_mem_nil _ he)
  · intro y hy
    exact hy


def RowHit {α : Type} (src : KV (List α)) (rows : List (KV (List α))) (e : α) : Prop :=
  ∃ row, row ∈ rows ∧ row.k = src.k ∧ e ∈ row.v

def RowsComplete {α : Type} (input rows : List (KV (List α))) : Prop :=
  ∀ src, src ∈ input → ∀ e, e ∈ src.v → RowHit src rows e

def InGroupState {α : Type} (src : KV (List α)) (curK : String) (curV : List α)
    (acc : List (KV (List α))) (e : α) : Prop :=
  (src.k = curK ∧ e ∈ curV) ∨
    ∃ row, row ∈ acc ∧ row.k = src.k ∧ e ∈ row.v

def StateComplete {α : Type} (done : List (KV (List α))) (curK : String) (curV : List α)
    (acc : List (KV (List α))) : Prop :=
  ∀ src, src ∈ done → ∀ e, e ∈ src.v → InGroupState src curK curV acc e

theorem rowsComplete_shift {α : Type} (done : List (KV (List α))) (y : KV (List α))
    (yt out : List (KV (List α))) :
    RowsComplete ((y :: done) ++ yt) out → RowsComplete (done ++ (y :: yt)) out := by
  intro h src hsrc e he
  apply h src _ e he
  rw [List.mem_append] at hsrc ⊢
  rcases hsrc with hd | hyt
  · exact Or.inl (List.mem_cons_of_mem y hd)
  · rcases List.mem_cons.mp hyt with hy | ht
    · exact Or.inl (hy ▸ List.mem_cons_self y done)
    · exact Or.inr ht

theorem stateComplete_step_same {α : Type} (done : List (KV (List α))) (y : KV (List α))
    (curK : String) (curV : List α) (acc : List (KV (List α))) :
    y.k = curK →
    StateComplete done curK curV acc →
    StateComplete (y :: done) curK (Lib.OrderedMap.revAppend y.v curV) acc := by
  intro hyk hdone src hsrc e he
  rcases List.mem_cons.mp hsrc with hy | hd
  · subst src
    exact Or.inl ⟨hyk, (mem_revAppend e y.v curV).mpr (Or.inl he)⟩
  · rcases hdone src hd e he with hcur | hacc
    · exact Or.inl ⟨hcur.1, (mem_revAppend e y.v curV).mpr (Or.inr hcur.2)⟩
    · exact Or.inr hacc

theorem acc_mem_step_new {α : Type} (started : Bool) (curK : String) (curV : List α)
    (acc : List (KV (List α))) (row : KV (List α)) :
    row ∈ acc →
    row ∈ (if h : started = true then
      { k := curK, v := Lib.OrderedMap.reverse curV } :: acc else acc) := by
  intro hrow
  by_cases hs : started = true
  · rw [dif_pos hs]
    exact List.mem_cons_of_mem _ hrow
  · rw [dif_neg hs]
    exact hrow

theorem stateComplete_step_new {α : Type} (done : List (KV (List α))) (y : KV (List α))
    (started : Bool) (curK : String) (curV : List α) (acc : List (KV (List α))) :
    (started = false → curV = []) →
    StateComplete done curK curV acc →
    StateComplete (y :: done) y.k (Lib.OrderedMap.reverse y.v)
      (if h : started = true then { k := curK, v := Lib.OrderedMap.reverse curV } :: acc else acc) := by
  intro hinv hdone src hsrc e he
  rcases List.mem_cons.mp hsrc with hy | hd
  · subst src
    exact Or.inl ⟨rfl, (mem_reverse e y.v).mpr he⟩
  · rcases hdone src hd e he with hcur | hacc
    · cases started with
      | false =>
          have hempty : curV = [] := hinv rfl
          rw [hempty] at hcur
          exact False.elim (List.not_mem_nil e hcur.2)
      | true =>
          exact Or.inr ⟨{ k := curK, v := Lib.OrderedMap.reverse curV }, by
            rw [dif_pos rfl]
            exact List.mem_cons_self _ _, hcur.1.symm, (mem_reverse e curV).mpr hcur.2⟩
    · rcases hacc with ⟨row, hrow, hkey, hein⟩
      exact Or.inr ⟨row, acc_mem_step_new started curK curV acc row hrow, hkey, hein⟩

theorem group_go_complete {α : Type} :
    ∀ (started : Bool) (curK : String) (curV : List α)
      (acc ys : List (KV (List α))),
      (∀ done : List (KV (List α)),
        (started = false → curV = []) →
        StateComplete done curK curV acc →
        RowsComplete (done ++ ys) (Lib.Hyper.group.go started curK curV acc ys)) := by
  intro started curK curV acc ys
  induction started, curK, curV, acc, ys using Lib.Hyper.group.go.induct with
  | case1 curK curV acc =>
      intro done hinv hdone
      rw [Lib.Hyper.group.go.eq_1]
      rw [if_pos rfl]
      rw [List.append_nil]
      intro src hsrc e he
      rcases hdone src hsrc e he with hcur | hacc2
      · exact ⟨{ k := curK, v := Lib.OrderedMap.reverse curV }, by
          rw [mem_revAppend]
          exact Or.inr (List.mem_cons_self _ []),
          hcur.1.symm, (mem_reverse e curV).mpr hcur.2⟩
      · rcases hacc2 with ⟨row, hrow, hkey, hein⟩
        exact ⟨row, by
          rw [mem_revAppend]
          exact Or.inl hrow, hkey, hein⟩
  | case2 started curK curV acc hnot =>
      intro done hinv hdone
      rw [Lib.Hyper.group.go.eq_1]
      rw [if_neg hnot]
      rw [List.append_nil]
      intro src hsrc e he
      rcases hdone src hsrc e he with hcur | hacc2
      · have hsfalse : started = false := by
          cases started with
          | false => rfl
          | true => exact False.elim (hnot rfl)
        have hempty : curV = [] := hinv hsfalse
        rw [hempty] at hcur
        exact False.elim (List.not_mem_nil e hcur.2)
      · rcases hacc2 with ⟨row, hrow, hkey, hein⟩
        exact ⟨row, (mem_reverse row acc).mpr hrow, hkey, hein⟩
  | case3 started curK curV acc y yt hsame ih =>
      intro done hinv hdone
      rw [Lib.Hyper.group.go.eq_2]
      rw [if_pos hsame]
      apply rowsComplete_shift
      apply ih (y :: done)
      · intro hfalse
        exact False.elim (Bool.noConfusion hfalse)
      · have hkbeq : (y.k == curK) = true := (Bool.and_eq_true_iff.mp hsame).2
        exact stateComplete_step_same done y curK curV acc (beq_iff_eq.mp hkbeq) hdone
  | case4 started curK curV acc y yt hdiff acc1 ih =>
      intro done hinv hdone
      rw [Lib.Hyper.group.go.eq_2]
      rw [if_neg hdiff]
      apply rowsComplete_shift
      apply ih (y :: done)
      · intro hfalse
        exact False.elim (Bool.noConfusion hfalse)
      · exact stateComplete_step_new done y started curK curV acc hinv hdone

theorem group_complete {α : Type} (xs : List (KV (List α))) :
    RowsComplete xs (Lib.Hyper.group xs) := by
  unfold Lib.Hyper.group
  have h := group_go_complete false "" [] [] xs [] (by intro _; rfl)
  exact h (by
    intro src hsrc
    exact False.elim (List.not_mem_nil _ hsrc))


def StrictKeys {α : Type} (rows : List (KV (List α))) : Prop :=
  List.Pairwise (fun a b => a.k < b.k) rows

theorem strictKeys_tail {α : Type} {x : KV (List α)} {xs : List (KV (List α))} :
    StrictKeys (x :: xs) → StrictKeys xs := by
  intro h
  exact (List.pairwise_cons.mp h).2

theorem strictKeys_head_lt {α : Type} {x row : KV (List α)} {xs : List (KV (List α))} :
    StrictKeys (x :: xs) → row ∈ xs → x.k < row.k := by
  intro h hrow
  exact (List.pairwise_cons.mp h).1 row hrow

theorem lookupQ_eq_some_of_strictKeys {α : Type} :
    ∀ (rows : List (KV (List α))) (row : KV (List α)),
      StrictKeys rows → row ∈ rows →
      Lib.OrderedMap.lookupQ row.k rows = some row.v := by
  intro rows row
  induction rows with
  | nil =>
      intro hs hmem
      exact False.elim (List.not_mem_nil _ hmem)
  | cons x xs ih =>
      intro hs hmem
      unfold Lib.OrderedMap.lookupQ
      rcases List.mem_cons.mp hmem with hx | htail
      · subst row
        have hbeq : (x.k == x.k) = true := beq_iff_eq.mpr rfl
        rw [if_pos hbeq]
      · have hlt : x.k < row.k := strictKeys_head_lt hs htail
        have hne : x.k ≠ row.k := by
          intro heq
          rw [heq] at hlt
          exact String.lt_irrefl row.k hlt
        have hbeqfalse : (x.k == row.k) = false := beq_false_of_ne hne
        rw [if_neg (ne_true_of_eq_false hbeqfalse)]
        have hxnotlt : ¬ x.k < row.k → False := by
          intro h
          exact h hlt
        have hxlt : x.k < row.k := hlt
        rw [if_pos hxlt]
        exact ih (strictKeys_tail hs) htail


theorem revAppend_eq_reverse_append {α : Type} :
    ∀ acc ys : List α,
      Lib.OrderedMap.revAppend acc ys = acc.reverse ++ ys
  | [], ys => by
      rw [Lib.OrderedMap.revAppend.eq_1]
      rfl
  | x :: acc, ys => by
      rw [Lib.OrderedMap.revAppend.eq_2]
      rw [revAppend_eq_reverse_append acc (x :: ys)]
      rw [List.reverse_cons]
      rw [List.append_assoc]
      rfl

theorem reverse_eq_list_reverse {α : Type} (xs : List α) :
    Lib.OrderedMap.reverse xs = xs.reverse := by
  unfold Lib.OrderedMap.reverse
  rw [revAppend_eq_reverse_append]
  rw [List.append_nil]

theorem pairwise_append {α : Type} {R : α → α → Prop} :
    ∀ xs ys : List α,
      List.Pairwise R xs → List.Pairwise R ys →
      (∀ x, x ∈ xs → ∀ y, y ∈ ys → R x y) →
      List.Pairwise R (xs ++ ys)
  | [], ys => by
      intro hx hy hxy
      exact hy
  | x :: xs, ys => by
      intro hx hy hxy
      rw [List.cons_append]
      apply List.Pairwise.cons
      · intro z hz
        rw [List.mem_append] at hz
        rcases hz with hzxs | hzys
        · exact (List.pairwise_cons.mp hx).1 z hzxs
        · exact hxy x (List.mem_cons_self x xs) z hzys
      · exact pairwise_append xs ys (List.pairwise_cons.mp hx).2 hy (fun a ha b hb =>
          hxy a (List.mem_cons_of_mem x ha) b hb)

theorem strictKeys_singleton {α : Type} (row : KV (List α)) : StrictKeys [row] := by
  unfold StrictKeys
  exact List.Pairwise.cons (fun y hy => False.elim (List.not_mem_nil _ hy)) List.Pairwise.nil


@[reducible] def NonstrictKeys {α : Type} (rows : List (KV (List (Edge α)))) : Prop :=
  List.Pairwise (fun a b => keyLE edgeKey a b = true) rows

theorem nonstrictKeys_tail {α : Type} {x : KV (List (Edge α))} {xs : List (KV (List (Edge α)))} :
    NonstrictKeys (x :: xs) → NonstrictKeys xs := by
  intro h
  exact (List.pairwise_cons.mp h).2

theorem nonstrictKeys_head {α : Type} {x y : KV (List (Edge α))} {xs : List (KV (List (Edge α)))} :
    NonstrictKeys (x :: xs) → y ∈ xs → x.k ≤ y.k := by
  intro h hy
  exact of_decide_eq_true ((List.pairwise_cons.mp h).1 y hy)

theorem strictKeys_snoc {α : Type} (rows : List (KV (List (Edge α)))) (row : KV (List (Edge α))) :
    StrictKeys rows →
    (∀ x, x ∈ rows → x.k < row.k) →
    StrictKeys (rows ++ [row]) := by
  intro hs hb
  unfold StrictKeys at hs ⊢
  exact pairwise_append rows [row] hs (strictKeys_singleton row) (fun x hx y hy => by
    have hyrow : y = row := by
      rcases List.mem_singleton.mp hy with h
      exact h
    rw [hyrow]
    exact hb x hx)

structure GroupOrderInv {α : Type} (started : Bool) (curK : String)
    (acc ys : List (KV (List (Edge α)))) : Prop where
  accSorted : StrictKeys acc.reverse
  accBelow : started = true → ∀ row, row ∈ acc.reverse → row.k < curK
  ysSorted : NonstrictKeys ys
  curLe : started = true → ∀ y, y ∈ ys → curK ≤ y.k
  accEmpty : started = false → acc = []

theorem group_order_inv_tail_same {α : Type} (started : Bool) (curK : String)
    (acc : List (KV (List (Edge α)))) (y : KV (List (Edge α))) (yt : List (KV (List (Edge α)))) :
    (started && y.k == curK) = true →
    GroupOrderInv started curK acc (y :: yt) →
    GroupOrderInv true curK acc yt := by
  intro hsame h
  have hkbeq : (y.k == curK) = true := (Bool.and_eq_true_iff.mp hsame).2
  have hky : y.k = curK := beq_iff_eq.mp hkbeq
  exact {
    accSorted := h.accSorted
    accBelow := by
      intro _ row hrow
      have hs : started = true := (Bool.and_eq_true_iff.mp hsame).1
      exact h.accBelow hs row hrow
    ysSorted := nonstrictKeys_tail h.ysSorted
    curLe := by
      intro _ z hz
      have hyz : y.k ≤ z.k := nonstrictKeys_head h.ysSorted hz
      rw [hky] at hyz
      exact hyz
    accEmpty := by
      intro hf
      exact False.elim (Bool.noConfusion hf)
  }

theorem group_order_inv_tail_new {α : Type} (started : Bool) (curK : String)
    (curV : List (Edge α)) (acc : List (KV (List (Edge α)))) (y : KV (List (Edge α))) (yt : List (KV (List (Edge α)))) :
    ¬(started && y.k == curK) = true →
    GroupOrderInv started curK acc (y :: yt) →
    GroupOrderInv true y.k
      (if h : started = true then { k := curK, v := Lib.OrderedMap.reverse curV } :: acc else acc) yt := by
  intro hdiff h
  have hstarted_false_of_not : ¬started = true → started = false := by
    intro hn
    cases started with
    | false => rfl
    | true => exact False.elim (hn rfl)
  have hcurY : started = true → curK < y.k := by
    intro hs
    have hle : curK ≤ y.k := h.curLe hs y (List.mem_cons_self y yt)
    have hne : curK ≠ y.k := by
      intro heq
      have hb : (y.k == curK) = true := beq_iff_eq.mpr heq.symm
      have hand : (started && y.k == curK) = true := by
        rw [hs, hb]
        rfl
      exact hdiff hand
    exact string_lt_of_ne_not_gt hne hle
  exact {
    accSorted := by
      by_cases hs : started = true
      · change StrictKeys ((if hh : started = true then { k := curK, v := Lib.OrderedMap.reverse curV } :: acc else acc).reverse)
        rw [dif_pos hs]
        rw [List.reverse_cons]
        exact strictKeys_snoc acc.reverse { k := curK, v := Lib.OrderedMap.reverse curV }
          h.accSorted (fun x hx => h.accBelow hs x hx)
      · change StrictKeys ((if hh : started = true then { k := curK, v := Lib.OrderedMap.reverse curV } :: acc else acc).reverse)
        rw [dif_neg hs]
        have hsfalse : started = false := hstarted_false_of_not hs
        rw [h.accEmpty hsfalse]
        unfold StrictKeys
        exact List.Pairwise.nil
    accBelow := by
      intro _ row hrow
      by_cases hs : started = true
      · change row ∈ ((if hh : started = true then { k := curK, v := Lib.OrderedMap.reverse curV } :: acc else acc).reverse) at hrow
        rw [dif_pos hs, List.reverse_cons, List.mem_append] at hrow
        rcases hrow with hold | hlast
        · exact string_lt_trans (h.accBelow hs row hold) (hcurY hs)
        · have hreq : row = { k := curK, v := Lib.OrderedMap.reverse curV } := List.mem_singleton.mp hlast
          rw [hreq]
          exact hcurY hs
      · change row ∈ ((if hh : started = true then { k := curK, v := Lib.OrderedMap.reverse curV } :: acc else acc).reverse) at hrow
        rw [dif_neg hs] at hrow
        have hsfalse : started = false := hstarted_false_of_not hs
        rw [h.accEmpty hsfalse] at hrow
        exact False.elim (List.not_mem_nil _ hrow)
    ysSorted := nonstrictKeys_tail h.ysSorted
    curLe := by
      intro _ z hz
      exact nonstrictKeys_head h.ysSorted hz
    accEmpty := by
      intro hf
      exact False.elim (Bool.noConfusion hf)
  }


theorem group_go_strictKeys {α : Type} :
    ∀ (started : Bool) (curK : String) (curV : List (Edge α))
      (acc ys : List (KV (List (Edge α)))),
      GroupOrderInv started curK acc ys →
      StrictKeys (Lib.Hyper.group.go started curK curV acc ys) := by
  intro started curK curV acc ys
  induction started, curK, curV, acc, ys using Lib.Hyper.group.go.induct with
  | case1 curK curV acc =>
      intro h
      rw [Lib.Hyper.group.go.eq_1]
      rw [if_pos rfl]
      rw [revAppend_eq_reverse_append]
      exact strictKeys_snoc acc.reverse { k := curK, v := Lib.OrderedMap.reverse curV }
        h.accSorted (h.accBelow rfl)
  | case2 started curK curV acc hnot =>
      intro h
      rw [Lib.Hyper.group.go.eq_1]
      rw [if_neg hnot]
      have hsfalse : started = false := by
        cases started with
        | false => rfl
        | true => exact False.elim (hnot rfl)
      rw [h.accEmpty hsfalse]
      exact List.Pairwise.nil
  | case3 started curK curV acc y yt hsame ih =>
      intro h
      rw [Lib.Hyper.group.go.eq_2]
      rw [if_pos hsame]
      exact ih (group_order_inv_tail_same started curK acc y yt hsame h)
  | case4 started curK curV acc y yt hdiff acc1 ih =>
      intro h
      rw [Lib.Hyper.group.go.eq_2]
      rw [if_neg hdiff]
      exact ih (group_order_inv_tail_new started curK curV acc y yt hdiff h)

theorem group_strictKeys_of_sorted {α : Type} (xs : List (KV (List (Edge α)))) :
    NonstrictKeys xs → StrictKeys (Lib.Hyper.group xs) := by
  intro hs
  unfold Lib.Hyper.group
  apply group_go_strictKeys
  exact {
    accSorted := by
      unfold StrictKeys
      exact List.Pairwise.nil
    accBelow := by
      intro hf
      exact False.elim (Bool.noConfusion hf)
    ysSorted := hs
    curLe := by
      intro hf
      exact False.elim (Bool.noConfusion hf)
    accEmpty := by
      intro _
      rfl
  }


theorem mem_stableSortQ {α : Type} (key : α → String) (x : α) (xs : List α) :
    x ∈ Lib.OrderedMap.stableSortQ key xs ↔ x ∈ xs :=
  (stableSortQ_perm_keys key xs).mem_iff


theorem mem_dedupeSorted_go (x : String) :
    ∀ (acc ys : List String), x ∈ Lib.OrderedMap.dedupeSorted.go acc ys ↔ x ∈ acc ∨ x ∈ ys := by
  intro acc ys
  induction acc, ys using Lib.OrderedMap.dedupeSorted.go.induct with
  | case1 acc =>
      rw [Lib.OrderedMap.dedupeSorted.go.eq_1, mem_reverse]
      simp
  | case2 z tail ih =>
      rw [Lib.OrderedMap.dedupeSorted.go.eq_2]
      rw [ih]
      constructor
      · intro h
        rcases h with hz | ht
        · rcases List.mem_cons.mp hz with hxz | hnil
          · rw [hxz]
            exact Or.inr (List.mem_cons_self _ _)
          · cases hnil
        · exact Or.inr (List.mem_cons_of_mem _ ht)
      · intro h
        rcases h with hnil | hzt
        · cases hnil
        · rcases List.mem_cons.mp hzt with hxz | ht
          · rw [hxz]
            exact Or.inl (List.mem_cons_self _ _)
          · exact Or.inr ht
  | case3 z tail z1 tail1 hyz ih =>
      rw [Lib.OrderedMap.dedupeSorted.go.eq_3]
      rw [if_pos hyz]
      rw [ih]
      have hyzeq : z = z1 := beq_iff_eq.mp hyz
      constructor
      · intro h
        rcases h with hacc | ht
        · exact Or.inl hacc
        · exact Or.inr (List.mem_cons_of_mem _ ht)
      · intro h
        rcases h with hacc | hzt
        · exact Or.inl hacc
        · rcases List.mem_cons.mp hzt with hxz | ht
          · have hxz1 : x = z1 := hxz.trans hyzeq
            rw [hxz1]
            exact Or.inl (List.mem_cons_self _ _)
          · exact Or.inr ht
  | case4 z tail z1 tail1 hyz ih =>
      rw [Lib.OrderedMap.dedupeSorted.go.eq_3]
      rw [if_neg hyz]
      rw [ih]
      constructor
      · intro h
        rcases h with hmem | ht
        · rcases List.mem_cons.mp hmem with hxz | hrest
          · rw [hxz]
            exact Or.inr (List.mem_cons_self _ _)
          · rcases List.mem_cons.mp hrest with hxz1 | htail1
            · rw [hxz1]
              exact Or.inl (List.mem_cons_self _ _)
            · exact Or.inl (List.mem_cons_of_mem _ htail1)
        · exact Or.inr (List.mem_cons_of_mem _ ht)
      · intro h
        rcases h with hacc | hzt
        · rcases List.mem_cons.mp hacc with hxz1 | htailacc
          · rw [hxz1]
            exact Or.inl (List.mem_cons_of_mem z (List.mem_cons_self z1 tail1))
          · exact Or.inl (List.mem_cons_of_mem z (List.mem_cons_of_mem z1 htailacc))
        · rcases List.mem_cons.mp hzt with hxz | ht
          · rw [hxz]
            exact Or.inl (List.mem_cons_self z (z1 :: tail1))
          · exact Or.inr ht


theorem mem_dedupeSorted (x : String) (xs : List String) :
    x ∈ Lib.OrderedMap.dedupeSorted xs ↔ x ∈ xs := by
  unfold Lib.OrderedMap.dedupeSorted
  rw [mem_dedupeSorted_go]
  simp

theorem mem_collapseS (x : String) (xs : List String) :
    x ∈ Lib.Hyper.collapseS xs ↔ x ∈ xs := by
  unfold Lib.Hyper.collapseS
  rw [mem_dedupeSorted]
  exact mem_stableSortQ (fun s : String => s) x xs

theorem mem_startKeys_delta_iff (k : String) (deltas : List Lib.Hyper.NQ) :
    k ∈ startKeys (Lib.Hyper.Start.delta deltas) ↔
      ∃ x ∈ deltas, Lib.Hyper.nqKey x = k := by
  unfold startKeys
  rw [mem_collapseS]
  constructor
  · intro hk
    rcases List.mem_map.mp hk with ⟨x, hx, hkx⟩
    exact ⟨x, hx, hkx⟩
  · intro h
    rcases h with ⟨x, hx, hkx⟩
    exact List.mem_map.mpr ⟨x, hx, hkx⟩

theorem mem_foldl_revAppend {α : Type} (x : KV α) :
    ∀ (acc : List (KV α)) (xss : List (List (KV α))),
      x ∈ List.foldl (fun acc xs => Lib.OrderedMap.revAppend xs acc) acc xss ↔
        x ∈ acc ∨ ∃ xs, xs ∈ xss ∧ x ∈ xs
  | acc, [] => by
      simp
  | acc, xs :: xss => by
      change x ∈ List.foldl (fun acc xs => Lib.OrderedMap.revAppend xs acc)
          (Lib.OrderedMap.revAppend xs acc) xss ↔ _
      rw [mem_foldl_revAppend x (Lib.OrderedMap.revAppend xs acc) xss]
      constructor
      · intro h
        rcases h with hacc | htail
        · rw [mem_revAppend] at hacc
          rcases hacc with hxs | haccold
          · exact Or.inr ⟨xs, List.mem_cons_self xs xss, hxs⟩
          · exact Or.inl haccold
        · rcases htail with ⟨ys, hys, hx⟩
          exact Or.inr ⟨ys, List.mem_cons_of_mem xs hys, hx⟩
      · intro h
        rcases h with hacc | hex
        · exact Or.inl ((mem_revAppend x xs acc).mpr (Or.inr hacc))
        · rcases hex with ⟨ys, hys, hx⟩
          rcases List.mem_cons.mp hys with hyseq | hystail
          · subst ys
            exact Or.inl ((mem_revAppend x xs acc).mpr (Or.inl hx))
          · exact Or.inr ⟨ys, hystail, hx⟩

theorem mem_flattenPairs {α : Type} (x : KV α) (xss : List (List (KV α))) :
    x ∈ Lib.Hyper.flattenPairs xss ↔ ∃ xs, xs ∈ xss ∧ x ∈ xs := by
  rw [Lib.Hyper.flattenPairs.eq_1]
  rw [mem_reverse]
  rw [mem_foldl_revAppend]
  simp

theorem mem_premPairs_go {α : Type} (e : Lib.Hyper.Edge α) (x : KV (List (Lib.Hyper.Edge α))) :
    ∀ ps : List Lib.Hyper.NQ,
      x ∈ Lib.Hyper.premPairs.go e ps ↔
        ∃ p, p ∈ ps ∧ x = { k := Lib.Hyper.nqKey p, v := [e] }
  | [] => by
      rw [Lib.Hyper.premPairs.go.eq_1]
      simp
  | p :: ps => by
      rw [Lib.Hyper.premPairs.go.eq_2]
      constructor
      · intro hx
        rcases List.mem_cons.mp hx with hxhead | hxtail
        · exact ⟨p, List.mem_cons_self p ps, hxhead⟩
        · rcases (mem_premPairs_go e x ps).mp hxtail with ⟨q, hq, hxq⟩
          exact ⟨q, List.mem_cons_of_mem p hq, hxq⟩
      · intro h
        rcases h with ⟨q, hq, hxq⟩
        rcases List.mem_cons.mp hq with hqeq | hqtail
        · subst q
          rw [hxq]
          exact List.mem_cons_self _ _
        · exact List.mem_cons_of_mem _ ((mem_premPairs_go e x ps).mpr ⟨q, hqtail, hxq⟩)

theorem mem_premPairs {α : Type} (e : Lib.Hyper.Edge α) (x : KV (List (Lib.Hyper.Edge α))) :
    x ∈ Lib.Hyper.premPairs e ↔
      ∃ p, p ∈ Lib.Hyper.uniquePrem e.prem ∧ x = { k := Lib.Hyper.nqKey p, v := [e] } := by
  rw [Lib.Hyper.premPairs.eq_1]
  exact mem_premPairs_go e x (Lib.Hyper.uniquePrem e.prem)

theorem mem_premRowInput {α : Type} (es : List (Lib.Hyper.Edge α)) (x : KV (List (Lib.Hyper.Edge α))) :
    x ∈ Lib.Hyper.flattenPairs (List.map Lib.Hyper.premPairs es) ↔
      ∃ e, e ∈ es ∧ ∃ p, p ∈ Lib.Hyper.uniquePrem e.prem ∧
        x = { k := Lib.Hyper.nqKey p, v := [e] } := by
  rw [mem_flattenPairs]
  constructor
  · intro h
    rcases h with ⟨xs, hxs, hx⟩
    rcases List.mem_map.mp hxs with ⟨e, he, hxs⟩
    subst xs
    rcases (mem_premPairs e x).mp hx with ⟨p, hp, hxp⟩
    exact ⟨e, he, p, hp, hxp⟩
  · intro h
    rcases h with ⟨e, he, p, hp, hxp⟩
    exact ⟨Lib.Hyper.premPairs e, List.mem_map.mpr ⟨e, he, rfl⟩,
      (mem_premPairs e x).mpr ⟨p, hp, hxp⟩⟩

theorem lookupQ_some_key {α : Type} :
    ∀ (rows : List (KV α)) (k : String) (v : α),
      Lib.OrderedMap.lookupQ k rows = some v →
        ∃ row, row ∈ rows ∧ row.k = k ∧ row.v = v
  | [], k, v => by
      intro h
      rw [Lib.OrderedMap.lookupQ.eq_1] at h
      cases h
  | x :: xs, k, v => by
      intro h
      rw [Lib.OrderedMap.lookupQ.eq_2] at h
      by_cases hb : (x.k == k) = true
      · rw [if_pos hb] at h
        injection h with hv
        exact ⟨x, List.mem_cons_self x xs, beq_iff_eq.mp hb, hv⟩
      · rw [if_neg hb] at h
        by_cases hlt : x.k < k
        · rw [if_pos hlt] at h
          rcases lookupQ_some_key xs k v h with ⟨row, hrow, hk, hv⟩
          exact ⟨row, List.mem_cons_of_mem x hrow, hk, hv⟩
        · rw [if_neg hlt] at h
          cases h

theorem edgesBy_mem_some {α : Type} (rows : List (KV (List (Lib.Hyper.Edge α))))
    (q : Lib.Hyper.NQ) (e : Lib.Hyper.Edge α) :
    e ∈ Lib.Hyper.edgesBy rows q →
      ∃ es, Lib.OrderedMap.lookupQ (Lib.Hyper.nqKey q) rows = some es ∧ e ∈ es := by
  intro h
  rw [Lib.Hyper.edgesBy.eq_1] at h
  cases hlook : Lib.OrderedMap.lookupQ (Lib.Hyper.nqKey q) rows with
  | none =>
      rw [hlook] at h
      exact False.elim (List.not_mem_nil _ h)
  | some es =>
      rw [hlook] at h
      exact ⟨es, rfl, h⟩

theorem mem_edgesBy_of_lookup {α : Type} (rows : List (KV (List (Lib.Hyper.Edge α))))
    (q : Lib.Hyper.NQ) (es : List (Lib.Hyper.Edge α)) (e : Lib.Hyper.Edge α) :
    Lib.OrderedMap.lookupQ (Lib.Hyper.nqKey q) rows = some es →
    e ∈ es → e ∈ Lib.Hyper.edgesBy rows q := by
  intro hlook he
  rw [Lib.Hyper.edgesBy.eq_1]
  rw [hlook]
  exact he

def premIndexInput {α : Type} (es : List (Lib.Hyper.Edge α)) : List (KV (List (Lib.Hyper.Edge α))) :=
  Lib.Hyper.flattenPairs (List.map Lib.Hyper.premPairs es)

def premIndexSorted {α : Type} (es : List (Lib.Hyper.Edge α)) : List (KV (List (Lib.Hyper.Edge α))) :=
  Lib.OrderedMap.stableSortQ Lib.Hyper.edgeKey (premIndexInput es)

def premIndexRows {α : Type} (es : List (Lib.Hyper.Edge α)) : List (KV (List (Lib.Hyper.Edge α))) :=
  Lib.Hyper.group (premIndexSorted es)

theorem build_byPrem_rows {α : Type} (es : List (Lib.Hyper.Edge α)) :
    (Lib.Hyper.build es).byPrem = premIndexRows es := by
  rw [Lib.Hyper.build.eq_1]
  rfl

theorem mem_premIndexSorted {α : Type} (es : List (Lib.Hyper.Edge α))
    (x : KV (List (Lib.Hyper.Edge α))) :
    x ∈ premIndexSorted es ↔
      ∃ e, e ∈ es ∧ ∃ p, p ∈ Lib.Hyper.uniquePrem e.prem ∧
        x = { k := Lib.Hyper.nqKey p, v := [e] } := by
  unfold premIndexSorted
  rw [mem_stableSortQ]
  exact mem_premRowInput es x

theorem premIndexRows_strict {α : Type} (es : List (Lib.Hyper.Edge α)) :
    StrictKeys (premIndexRows es) := by
  unfold premIndexRows premIndexSorted
  apply group_strictKeys_of_sorted
  exact stableSortQ_sorted_keys Lib.Hyper.edgeKey (premIndexInput es)

theorem build_byPrem_sound {α : Type} (es : List (Lib.Hyper.Edge α))
    (q : Lib.Hyper.NQ) (e : Lib.Hyper.Edge α) :
    e ∈ (Lib.Hyper.memOf (Lib.Hyper.build es)).fetch.byPrem q →
      e ∈ es ∧ ∃ p, p ∈ Lib.Hyper.uniquePrem e.prem ∧
        Lib.Hyper.nqKey p = Lib.Hyper.nqKey q := by
  intro hmem
  have hrows : e ∈ Lib.Hyper.edgesBy (premIndexRows es) q := by
    change e ∈ (Lib.Hyper.memOf (Lib.Hyper.build es)).fetch.byPrem q
    exact hmem
  rcases edgesBy_mem_some (premIndexRows es) q e hrows with ⟨vals, hlook, hevals⟩
  rcases lookupQ_some_key (premIndexRows es) (Lib.Hyper.nqKey q) vals hlook with
    ⟨outrow, houtrow, houtkey, houtval⟩
  have heinout : e ∈ outrow.v := by
    rw [houtval]
    exact hevals
  have hsound := group_sound (premIndexSorted es) outrow houtrow e heinout
  rcases hsound with ⟨src, hsrcsorted, hsrcoutkey, hesrc⟩
  rcases (mem_premIndexSorted es src).mp hsrcsorted with ⟨e0, he0, p, hp, hsrceq⟩
  subst src
  have heeq : e = e0 := by
    rcases List.mem_cons.mp hesrc with hh | ht
    · exact hh
    · exact False.elim (List.not_mem_nil _ ht)
  subst e
  have hkeys : Lib.Hyper.nqKey p = Lib.Hyper.nqKey q := by
    exact hsrcoutkey.trans houtkey
  exact ⟨he0, p, hp, hkeys⟩


theorem list_beq_nil_iff {α : Type} [BEq α] (xs : List α) :
    (xs == []) = true ↔ xs = [] := by
  cases xs with
  | nil =>
      constructor
      · intro _
        rfl
      · intro _
        rfl
  | cons x xs =>
      constructor
      · intro h
        cases h
      · intro h
        cases h

theorem mem_uniquePrem_go_of_mem_acc (x : Lib.Hyper.NQ) :
    ∀ (seen : List String) (acc rest : List Lib.Hyper.NQ),
      x ∈ acc → x ∈ Lib.Hyper.uniquePrem.go seen acc rest := by
  intro seen acc rest
  induction rest generalizing seen acc with
  | nil =>
      intro hx
      rw [Lib.Hyper.uniquePrem.go.eq_1]
      exact (mem_reverse x acc).mpr hx
  | cons p more ih =>
      intro hx
      rw [Lib.Hyper.uniquePrem.go.eq_2]
      by_cases hseen : Lib.Hyper.memAny (Lib.Hyper.nqKey p) seen = true
      · rw [if_pos hseen]
        exact ih seen acc hx
      · rw [if_neg hseen]
        exact ih (Lib.Hyper.nqKey p :: seen) (p :: acc) (List.mem_cons_of_mem p hx)

theorem uniquePrem_nonempty_of_nonempty (ps : List Lib.Hyper.NQ) :
    ps ≠ [] → Lib.Hyper.uniquePrem ps ≠ [] := by
  intro hne hnil
  cases ps with
  | nil => exact hne rfl
  | cons p more =>
      rw [Lib.Hyper.uniquePrem.eq_1] at hnil
      rw [Lib.Hyper.uniquePrem.go.eq_2] at hnil
      rw [Lib.Hyper.memAny.eq_1] at hnil
      have hfalse : ¬(false = true) := by
        intro h
        exact Bool.noConfusion h
      rw [if_neg hfalse] at hnil
      have hpout : p ∈ Lib.Hyper.uniquePrem.go [Lib.Hyper.nqKey p] [p] more :=
        mem_uniquePrem_go_of_mem_acc p [Lib.Hyper.nqKey p] [p] more (List.mem_cons_self p [])
      rw [hnil] at hpout
      exact List.not_mem_nil _ hpout

theorem premKeys_eq_nil_iff (e : Lib.Hyper.Edge Bool) :
    premKeys e = [] ↔ e.prem = [] := by
  constructor
  · intro h
    cases hprem : e.prem with
    | nil => rfl
    | cons p ps =>
        have hne : Lib.Hyper.uniquePrem e.prem ≠ [] :=
          uniquePrem_nonempty_of_nonempty e.prem (by
            rw [hprem]
            intro hh
            exact List.noConfusion hh)
        cases hup : Lib.Hyper.uniquePrem e.prem with
        | nil => exact False.elim (hne hup)
        | cons x xs =>
            unfold premKeys at h
            rw [hup] at h
            exact List.noConfusion h
  · intro hp
    unfold premKeys
    rw [hp]
    rw [Lib.Hyper.uniquePrem.eq_1]
    rw [Lib.Hyper.uniquePrem.go.eq_1]
    rfl

theorem mem_emptyPrem_go {α : Type} (e : Lib.Hyper.Edge α) :
    ∀ (acc rest : List (Lib.Hyper.Edge α)),
      e ∈ Lib.Hyper.emptyPrem.go acc rest ↔
        e ∈ acc ∨ e ∈ rest ∧ e.prem = []
  | acc, [] => by
      rw [Lib.Hyper.emptyPrem.go.eq_1]
      rw [mem_reverse]
      simp
  | acc, x :: rest => by
      rw [Lib.Hyper.emptyPrem.go.eq_2]
      by_cases hx : (x.prem == []) = true
      · rw [if_pos hx]
        rw [mem_emptyPrem_go e (x :: acc) rest]
        constructor
        · intro h
          rcases h with hacc | hrest
          · rcases List.mem_cons.mp hacc with hex | heacc
            · subst x
              exact Or.inr ⟨List.mem_cons_self e rest, (list_beq_nil_iff e.prem).mp hx⟩
            · exact Or.inl heacc
          · rcases hrest with ⟨her, heempty⟩
            exact Or.inr ⟨List.mem_cons_of_mem x her, heempty⟩
        · intro h
          rcases h with heacc | hrest
          · exact Or.inl (List.mem_cons_of_mem x heacc)
          · rcases hrest with ⟨her, heempty⟩
            rcases List.mem_cons.mp her with hex | hertail
            · subst x
              exact Or.inl (List.mem_cons_self e acc)
            · exact Or.inr ⟨hertail, heempty⟩
      · rw [if_neg hx]
        rw [mem_emptyPrem_go e acc rest]
        constructor
        · intro h
          rcases h with hacc | hrest
          · exact Or.inl hacc
          · rcases hrest with ⟨her, heempty⟩
            exact Or.inr ⟨List.mem_cons_of_mem x her, heempty⟩
        · intro h
          rcases h with hacc | hrest
          · exact Or.inl hacc
          · rcases hrest with ⟨her, heempty⟩
            rcases List.mem_cons.mp her with hex | hertail
            · have hxempty : x.prem = [] := by
                rw [hex] at heempty
                exact heempty
              have hxtrue : (x.prem == []) = true := (list_beq_nil_iff x.prem).mpr hxempty
              exact False.elim (hx hxtrue)
            · exact Or.inr ⟨hertail, heempty⟩

theorem mem_emptyPrem {α : Type} (es : List (Lib.Hyper.Edge α)) (e : Lib.Hyper.Edge α) :
    e ∈ Lib.Hyper.emptyPrem es ↔ e ∈ es ∧ e.prem = [] := by
  rw [Lib.Hyper.emptyPrem.eq_1]
  rw [mem_emptyPrem_go]
  simp

theorem build_seedComplete (es : List (Lib.Hyper.Edge Bool)) :
    SeedComplete (Lib.Hyper.memOf (Lib.Hyper.build es)) := by
  intro e he hprem
  have hpempty : e.prem = [] := (premKeys_eq_nil_iff e).mp hprem
  change e ∈ Lib.Hyper.emptyPrem es
  exact (mem_emptyPrem es e).mpr ⟨he, hpempty⟩

theorem build_memWell {n : Nat} (C : Census n) (es : List (Lib.Hyper.Edge Bool))
    (edgeswell : EdgesWell C es) :
    MemWell C (C.liftGraph es) (Lib.Hyper.memOf (Lib.Hyper.build es)) := by
  intro q e hm
  rcases build_byPrem_sound es q e hm with ⟨he, hp⟩
  have well := edgeswell e he
  have hlift : C.liftEdge e ∈ C.liftGraph es := by
    unfold Census.liftGraph
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  exact ⟨well, hlift⟩


def KeyRoundtrip (key : String) : Prop :=
  Lib.Hyper.nqKey (Lib.Hyper.splitKey key) = key

theorem keySep_mem_nqKey_data (n : Lib.Hyper.NQ) :
    Lib.Hyper.keySep ∈ (Lib.Hyper.nqKey n).toList := by
  cases n with
  | mk kind q =>
    simp [Lib.Hyper.nqKey, String.toList]

theorem nqKey_splitKey_of_mem (key : String) (h : Lib.Hyper.keySep ∈ key.toList) :
    Lib.Hyper.nqKey (Lib.Hyper.splitKey key) = key := by
  cases key with
  | mk xs =>
    have hmem : Lib.Hyper.keySep ∈ xs := by
      simpa [String.toList] using h
    cases hsp : List.splitOn Lib.Hyper.keySep xs with
    | nil =>
      exact False.elim (List.splitOn_ne_nil Lib.Hyper.keySep xs hsp)
    | cons k rest =>
      have hrest : rest ≠ [] := by
        have htail := List.splitOn_tail_ne_nil_of_mem (a := Lib.Hyper.keySep) hmem
        simpa [hsp] using htail
      apply String.ext
      simp [Lib.Hyper.nqKey, Lib.Hyper.splitKey, hsp]
      calc k ++ Lib.Hyper.keySep :: [Lib.Hyper.keySep].intercalate rest
          = [Lib.Hyper.keySep].intercalate (k :: rest) := by
            rw [List.intercalate_cons_of_ne_nil hrest]
            simp [List.append_assoc]
        _ = [Lib.Hyper.keySep].intercalate (List.splitOn Lib.Hyper.keySep xs) := by rw [← hsp]
        _ = xs := List.intercalate_splitOn Lib.Hyper.keySep

theorem keyRoundtrip_nqKey (n : Lib.Hyper.NQ) :
    KeyRoundtrip (Lib.Hyper.nqKey n) :=
  nqKey_splitKey_of_mem (Lib.Hyper.nqKey n) (keySep_mem_nqKey_data n)

def PremRoundtrip {α : Type} (es : List (Lib.Hyper.Edge α)) : Prop :=
  ∀ e, e ∈ es → ∀ p, p ∈ Lib.Hyper.uniquePrem e.prem →
    KeyRoundtrip (Lib.Hyper.nqKey p)

theorem premRoundtrip {α : Type} (es : List (Lib.Hyper.Edge α)) : PremRoundtrip es := by
  intro e he p hp
  exact keyRoundtrip_nqKey p

theorem build_memCompletePrem_of_roundtrip (es : List (Lib.Hyper.Edge Bool))
    (roundtrip : PremRoundtrip es) :
    MemCompletePrem (Lib.Hyper.memOf (Lib.Hyper.build es)) := by
  intro key e he hk
  unfold premKeys at hk
  rcases List.mem_map.mp hk with ⟨p, hp, hpk⟩
  subst key
  let srcrow : KV (List (Lib.Hyper.Edge Bool)) :=
    { k := Lib.Hyper.nqKey p, v := [e] }
  have hsrcinput : srcrow ∈ premIndexInput es := by
    exact (mem_premRowInput es srcrow).mpr ⟨e, he, p, hp, rfl⟩
  have hsrcsorted : srcrow ∈ premIndexSorted es := by
    exact (mem_stableSortQ Lib.Hyper.edgeKey srcrow (premIndexInput es)).mpr hsrcinput
  have hcomplete := group_complete (premIndexSorted es) srcrow hsrcsorted e
      (List.mem_cons_self e [])
  rcases hcomplete with ⟨outrow, houtrow, houtkey, heout⟩
  have hstrict : StrictKeys (premIndexRows es) := premIndexRows_strict es
  have hlookuprow : Lib.OrderedMap.lookupQ outrow.k (premIndexRows es) = some outrow.v :=
    lookupQ_eq_some_of_strictKeys (premIndexRows es) outrow hstrict houtrow
  have hrt : KeyRoundtrip (Lib.Hyper.nqKey p) := roundtrip e he p hp
  have hlookup : Lib.OrderedMap.lookupQ (Lib.Hyper.nqKey (Lib.Hyper.splitKey (Lib.Hyper.nqKey p)))
      (premIndexRows es) = some outrow.v := by
    rw [hrt]
    have hq : outrow.k = Lib.Hyper.nqKey p := houtkey
    rw [← hq]
    exact hlookuprow
  change e ∈ Lib.Hyper.edgesBy (premIndexRows es) (Lib.Hyper.splitKey (Lib.Hyper.nqKey p))
  exact mem_edgesBy_of_lookup (premIndexRows es) (Lib.Hyper.splitKey (Lib.Hyper.nqKey p))
    outrow.v e hlookup heout

theorem build_memCompletePrem (es : List (Lib.Hyper.Edge Bool)) :
    MemCompletePrem (Lib.Hyper.memOf (Lib.Hyper.build es)) :=
  build_memCompletePrem_of_roundtrip es (premRoundtrip es)

theorem build_seedWell {n : Nat} (C : Census n) (es : List (Lib.Hyper.Edge Bool))
    (edgeswell : EdgesWell C es) :
    SeedWell C (C.liftGraph es) (Lib.Hyper.memOf (Lib.Hyper.build es)) := by
  intro e hseed
  change e ∈ Lib.Hyper.emptyPrem es at hseed
  rcases (mem_emptyPrem es e).mp hseed with ⟨he, hprem⟩
  have well := edgeswell e he
  have hlift : C.liftEdge e ∈ C.liftGraph es := by
    unfold Census.liftGraph
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  exact ⟨well, hlift⟩


theorem run_roots_closure_build {n : Nat} (C : Census n) (es : List (Lib.Hyper.Edge Bool))
    (stable : Bool) (base : List (Lib.OrderedMap.KV (Lib.Hyper.Cell Bool))) (roots : List Lib.Hyper.NQ)
    (fuel : Int) (p : Lib.Hyper.Pack Bool) :
    ¬ fuel ≤ 0 →
    (!stable && Lib.Hyper.meetsCycle (Lib.Hyper.memOf (Lib.Hyper.build es))
      (startKeys (Lib.Hyper.Start.roots roots))) = false →
    EdgesWell C es →
    TruePremisesInWork es (initialSt base (Lib.Hyper.Start.roots roots) fuel) →
    TruthVisible (initialSt base (Lib.Hyper.Start.roots roots) fuel) →
    Lib.Hyper.run sameBool boolSemiring stable (Lib.Hyper.memOf (Lib.Hyper.build es)) base
      (Lib.Hyper.Start.roots roots) fuel = Lib.Hyper.Ans.ok p →
    ∀ i, execTruth p.value (C.keyAt i) =
      Round2.Hypergraph.closure (C.liftGraph es)
        (C.liftState (initialSt base (Lib.Hyper.Start.roots roots) fuel).value) i := by
  intro hfuel hcycle edgeswell premcover cover hres
  exact run_roots_closure_liftGraph C (Lib.Hyper.memOf (Lib.Hyper.build es)) stable base roots fuel p
    hfuel hcycle
    (build_memWell C es edgeswell)
    (build_memCompletePrem es)
    (build_seedComplete es)
    (build_seedWell C es edgeswell)
    edgeswell premcover cover hres



theorem edgesWell_deltaEdges {n : Nat} (C : Census n) (es : List (Lib.Hyper.Edge Bool))
    (edgeswell : EdgesWell C es) :
    EdgesWell C (deltaEdges es) := by
  intro e he
  exact edgeswell e (List.mem_filter.mp he).1

theorem build_delta_memWell {n : Nat} (C : Census n) (es : List (Lib.Hyper.Edge Bool))
    (edgeswell : EdgesWell C es) :
    MemWell C (C.liftGraph (deltaEdges es))
      (deltaMem (Lib.Hyper.memOf (Lib.Hyper.build es))) := by
  intro q e hm
  rcases build_byPrem_sound es q e hm with ⟨he, p, hp, hkey⟩
  have well := edgeswell e he
  have hupne : Lib.Hyper.uniquePrem e.prem ≠ [] := List.ne_nil_of_mem hp
  have hfalse : (Lib.Hyper.uniquePrem e.prem).isEmpty = false :=
    List.isEmpty_eq_false.mpr hupne
  have hpred : (!(Lib.Hyper.uniquePrem e.prem).isEmpty) = true := by
    rw [hfalse]
    rfl
  have hdelta : e ∈ deltaEdges es := List.mem_filter.mpr ⟨he, hpred⟩
  have hlift : C.liftEdge e ∈ C.liftGraph (deltaEdges es) := by
    unfold Census.liftGraph
    exact List.mem_map.mpr ⟨e, hdelta, rfl⟩
  exact ⟨well, hlift⟩

theorem build_delta_memCompletePrem (es : List (Lib.Hyper.Edge Bool)) :
    MemCompletePrem (deltaMem (Lib.Hyper.memOf (Lib.Hyper.build es))) := by
  intro key e he hk
  have hefull : e ∈ es := (List.mem_filter.mp he).1
  exact build_memCompletePrem es key e hefull hk

/-- `Start.delta` refinement for the concrete `build/memOf` index.  The
conclusion is closure over the nonempty-premise subgraph, which is the exact
graph an incremental delta run can reach without re-seeding. -/
theorem run_delta_closure_build {n : Nat} (C : Census n) (es : List (Lib.Hyper.Edge Bool))
    (base : List (Lib.OrderedMap.KV (Lib.Hyper.Cell Bool))) (deltas : List Lib.Hyper.NQ)
    (fuel : Int) (p : Lib.Hyper.Pack Bool) :
    ¬ fuel ≤ 0 →
    EdgesWell C es →
    TruePremisesInWork (deltaEdges es) (initialSt base (Lib.Hyper.Start.delta deltas) fuel) →
    TruthVisible (initialSt base (Lib.Hyper.Start.delta deltas) fuel) →
    Lib.Hyper.run sameBool boolSemiring true (Lib.Hyper.memOf (Lib.Hyper.build es)) base
      (Lib.Hyper.Start.delta deltas) fuel = Lib.Hyper.Ans.ok p →
    ∀ i, execTruth p.value (C.keyAt i) =
      Round2.Hypergraph.closure (C.liftGraph (deltaEdges es))
        (C.liftState (initialSt base (Lib.Hyper.Start.delta deltas) fuel).value) i := by
  intro hfuel edgeswell premcover cover hres
  exact run_delta_closure_liftGraph C (Lib.Hyper.memOf (Lib.Hyper.build es)) base deltas fuel p
    hfuel
    (build_delta_memWell C es edgeswell)
    (build_delta_memCompletePrem es)
    (edgesWell_deltaEdges C es edgeswell)
    premcover cover hres


/-- Direct-`SatInv` `Start.delta` theorem for the concrete `build/memOf`
index.  This is the correct continuation-input form: no demand that every
true old premise still be in the worklist. -/
theorem run_delta_closure_build_sat {n : Nat} (C : Census n) (es : List (Lib.Hyper.Edge Bool))
    (base : List (Lib.OrderedMap.KV (Lib.Hyper.Cell Bool))) (deltas : List Lib.Hyper.NQ)
    (fuel : Int) (p : Lib.Hyper.Pack Bool) :
    ¬ fuel ≤ 0 →
    EdgesWell C es →
    SatInv C (deltaEdges es) (initialSt base (Lib.Hyper.Start.delta deltas) fuel) →
    TruthVisible (initialSt base (Lib.Hyper.Start.delta deltas) fuel) →
    Lib.Hyper.run sameBool boolSemiring true (Lib.Hyper.memOf (Lib.Hyper.build es)) base
      (Lib.Hyper.Start.delta deltas) fuel = Lib.Hyper.Ans.ok p →
    ∀ i, execTruth p.value (C.keyAt i) =
      Round2.Hypergraph.closure (C.liftGraph (deltaEdges es))
        (C.liftState (initialSt base (Lib.Hyper.Start.delta deltas) fuel).value) i := by
  intro hfuel edgeswell sat0 cover hres
  exact run_delta_closure_liftGraph_sat C (Lib.Hyper.memOf (Lib.Hyper.build es)) base deltas fuel p
    hfuel
    (build_delta_memWell C es edgeswell)
    (build_delta_memCompletePrem es)
    (edgesWell_deltaEdges C es edgeswell)
    sat0 cover hres

def StrictKeysKV {α : Type} (rows : List (KV α)) : Prop :=
  List.Pairwise (fun a b => a.k < b.k) rows

def NonstrictKeysKV {α : Type} (rows : List (KV α)) : Prop :=
  List.Pairwise (fun a b => keyLE (fun p => p.k) a b = true) rows

theorem strictKeysKV_tail {α : Type} {x : KV α} {xs : List (KV α)} :
    StrictKeysKV (x :: xs) → StrictKeysKV xs := by
  intro h
  exact (List.pairwise_cons.mp h).2

theorem nonstrictKeysKV_tail {α : Type} {x : KV α} {xs : List (KV α)} :
    NonstrictKeysKV (x :: xs) → NonstrictKeysKV xs := by
  intro h
  exact (List.pairwise_cons.mp h).2

theorem strictKeysKV_singleton {α : Type} (x : KV α) : StrictKeysKV [x] := by
  unfold StrictKeysKV
  exact List.Pairwise.cons (fun y hy => False.elim (List.not_mem_nil _ hy)) List.Pairwise.nil

theorem strictKeysKV_head_lt {α : Type} {x y : KV α} {xs : List (KV α)}
    (h : StrictKeysKV (x :: xs)) (hy : y ∈ xs) : x.k < y.k :=
  (List.pairwise_cons.mp h).1 y hy

theorem nonstrictKeysKV_head_le {α : Type} {x y : KV α} {xs : List (KV α)}
    (h : NonstrictKeysKV (x :: xs)) (hy : y ∈ xs) : ¬ y.k < x.k := by
  have hb := (List.pairwise_cons.mp h).1 y hy
  exact (keyLE_eq_not_lt (fun p => p.k) x y).mp hb

theorem strictKeysKV_lt_of_mem_append {α : Type} {xs ys : List (KV α)}
    (h : StrictKeysKV (xs ++ ys)) :
    ∀ x, x ∈ xs → ∀ y, y ∈ ys → x.k < y.k := by
  intro x hx y hy
  exact (List.pairwise_append.mp h).2.2 x hx y hy

theorem strictKeysKV_eq_of_perm_nonstrict {α : Type} :
    ∀ (xs ys : List (KV α)), StrictKeysKV xs → NonstrictKeysKV ys → xs.Perm ys → xs = ys := by
  intro xs
  induction xs with
  | nil =>
      intro ys hx hy hp
      exact (List.nil_perm.mp hp).symm
  | cons x xs ih =>
      intro ys hx hy hp
      cases ys with
      | nil =>
          have hxin : x ∈ ([] : List (KV α)) := (List.Perm.mem_iff hp).mp (by simp)
          exact False.elim (List.not_mem_nil _ hxin)
      | cons y ys' =>
          have hyin : y ∈ x :: xs := (List.Perm.mem_iff hp).mpr (by simp)
          have hxin : x ∈ y :: ys' := (List.Perm.mem_iff hp).mp (by simp)
          have heq : x = y := by
            rcases List.mem_cons.mp hyin with hyx | hyxs
            · exact hyx.symm
            · have hxy : x.k < y.k := strictKeysKV_head_lt hx hyxs
              rcases List.mem_cons.mp hxin with hxyeq | hxys
              · subst y
                exact False.elim (String.lt_irrefl x.k hxy)
              · have hnot : ¬ x.k < y.k := nonstrictKeysKV_head_le hy hxys
                exact False.elim (hnot hxy)
          subst y
          have htail : xs.Perm ys' := List.Perm.cons_inv hp
          rw [ih ys' (strictKeysKV_tail hx) (nonstrictKeysKV_tail hy) htail]

theorem stableSortQ_eq_self_of_strictKeysKV {α : Type} (m : List (KV α))
    (hs : StrictKeysKV m) :
    Lib.OrderedMap.stableSortQ (fun p => p.k) m = m := by
  have hsorted : NonstrictKeysKV (Lib.OrderedMap.stableSortQ (fun p => p.k) m) := by
    unfold NonstrictKeysKV
    exact stableSortQ_sorted_keys (fun p => p.k) m
  have hp : m.Perm (Lib.OrderedMap.stableSortQ (fun p => p.k) m) :=
    (stableSortQ_perm_keys (fun p => p.k) m).symm
  exact (strictKeysKV_eq_of_perm_nonstrict m _ hs hsorted hp).symm

theorem collapse_go_eq_self_of_strict {α : Type} :
    ∀ (acc rest : List (KV α)),
      StrictKeysKV (acc.reverse ++ rest) →
      Lib.Hyper.collapse.go acc rest = acc.reverse ++ rest := by
  intro acc rest
  induction acc, rest using Lib.Hyper.collapse.go.induct with
  | case1 acc =>
      intro hs
      rw [Lib.Hyper.collapse.go.eq_1]
      rw [reverse_eq_list_reverse]
      rw [List.append_nil]
  | case2 x xs y tail heq ih =>
      intro hs
      have hyx : y.k < x.k := by
        have hymem : y ∈ (y :: tail).reverse := by
          rw [List.reverse_cons]
          simp
        exact strictKeysKV_lt_of_mem_append hs y hymem x (by simp)
      have hxy : x.k = y.k := eq_of_beq heq
      rw [hxy] at hyx
      exact False.elim (String.lt_irrefl y.k hyx)
  | case3 x xs y tail hne ih =>
      intro hs
      rw [Lib.Hyper.collapse.go.eq_2]
      rw [if_neg hne]
      have hs' : StrictKeysKV ((x :: y :: tail).reverse ++ xs) := by
        rw [List.reverse_cons]
        rw [List.append_assoc]
        rw [List.singleton_append]
        exact hs
      have ihres := ih hs'
      rw [ihres]
      rw [List.reverse_cons]
      rw [List.append_assoc]
      rw [List.singleton_append]
  | case4 x xs ih =>
      intro hs
      rw [Lib.Hyper.collapse.go.eq_3]
      exact ih hs

theorem collapse_eq_self_of_strictKeysKV {α : Type} (m : List (KV α))
    (hs : StrictKeysKV m) :
    Lib.Hyper.collapse m = m := by
  rw [Lib.Hyper.collapse.eq_1]
  have h0 : StrictKeysKV (([] : List (KV α)).reverse ++ m) := by
    simpa using hs
  exact collapse_go_eq_self_of_strict [] m h0

theorem hyperBase_eq_self_of_strictKeysKV (base : List (KV (Cell Bool)))
    (hs : StrictKeysKV base) : hyperBase base = base := by
  unfold hyperBase
  rw [stableSortQ_eq_self_of_strictKeysKV base hs]
  exact collapse_eq_self_of_strictKeysKV base hs

theorem mem_insertKV_cases {α : Type} (k : String) (v : α) :
    ∀ (xs : List (KV α)) {z : KV α}, z ∈ insertKV k v xs →
      z = { k := k, v := v } ∨ z ∈ xs := by
  intro xs
  induction xs with
  | nil =>
      intro z hz
      simp [insertKV] at hz
      exact Or.inl hz
  | cons x xs ih =>
      intro z hz
      by_cases hxk : x.k == k
      · simp [insertKV, hxk] at hz
        rcases hz with hz | hz
        · exact Or.inl hz
        · exact Or.inr (by simp [hz])
      · by_cases hkx : k < x.k
        · simp [insertKV, hxk, hkx] at hz
          rcases hz with hz | hz
          · exact Or.inl hz
          · exact Or.inr (by simp [hz])
        · simp [insertKV, hxk, hkx] at hz
          rcases hz with hz | hz
          · exact Or.inr (by simp [hz])
          · rcases ih hz with hznew | hzold
            · exact Or.inl hznew
            · exact Or.inr (by simp [hzold])

theorem strictKeysKV_insertKV {α : Type} (k : String) (v : α) :
    ∀ (xs : List (KV α)), StrictKeysKV xs → StrictKeysKV (insertKV k v xs) := by
  intro xs
  induction xs with
  | nil =>
      intro hs
      simp [insertKV]
      exact strictKeysKV_singleton { k := k, v := v }
  | cons x xs ih =>
      intro hs
      by_cases hxk : x.k == k
      · have hxke : x.k = k := eq_of_beq hxk
        simp [insertKV, hxk]
        apply List.Pairwise.cons
        · intro y hy
          have hxylt : x.k < y.k := strictKeysKV_head_lt hs hy
          rw [hxke] at hxylt
          exact hxylt
        · exact strictKeysKV_tail hs
      · by_cases hkx : k < x.k
        · simp [insertKV, hxk, hkx]
          apply List.Pairwise.cons
          · intro y hy
            rcases List.mem_cons.mp hy with hyx | hyxs
            · subst y
              exact hkx
            · exact string_lt_trans hkx (strictKeysKV_head_lt hs hyxs)
          · apply List.Pairwise.cons
            · intro y hy
              exact strictKeysKV_head_lt hs hy
            · exact strictKeysKV_tail hs
        · have hxne : x.k ≠ k := ne_of_beq_false (Bool.of_not_eq_true hxk)
          have hxltk : x.k < k := string_lt_of_ne_not_gt hxne hkx
          simp [insertKV, hxk, hkx]
          apply List.Pairwise.cons
          · intro y hy
            rcases mem_insertKV_cases k v xs hy with hynew | hyold
            · subst y
              exact hxltk
            · exact strictKeysKV_head_lt hs hyold
          · exact ih (strictKeysKV_tail hs)

theorem strictKeysKV_putV {α : Type} (k : String) (v : α) (m : List (KV α)) :
    StrictKeysKV m → StrictKeysKV (Lib.Hyper.putV k v m) := by
  intro hs
  rw [putV_eq_insertKV]
  exact strictKeysKV_insertKV k v m hs

theorem strictKeysKV_initial_of_canonical (base : List (KV (Cell Bool)))
    (start : Lib.Hyper.Start) (fuel : Int) (hs : StrictKeysKV base) :
    StrictKeysKV (initialSt base start fuel).value := by
  unfold initialSt
  rw [hyperBase_eq_self_of_strictKeysKV base hs]
  exact hs

theorem strictKeysKV_applyOneSt (e : Lib.Hyper.Edge Bool) (st : Lib.Hyper.St Bool)
    (hs : StrictKeysKV st.value) : StrictKeysKV (applyOneSt e st).value := by
  unfold applyOneSt
  by_cases hc : edgeChanged e st = true
  · simp [hc]
    exact strictKeysKV_putV _ _ _ hs
  · simp [hc]
    exact hs

theorem strictKeysKV_applyEdges_go :
    ∀ (batch : List (Lib.Hyper.Edge Bool)) (st st' : Lib.Hyper.St Bool),
      Lib.Hyper.applyEdges.go boolSemiring sameBool batch st = Lib.Hyper.Cont.go st' →
      StrictKeysKV st.value → StrictKeysKV st'.value := by
  intro batch
  induction batch with
  | nil =>
      intro st st' hres hs
      rw [Lib.Hyper.applyEdges.go.eq_1] at hres
      have hst : st = st' := Lib.Hyper.Cont.go.inj hres
      subst st'
      exact hs
  | cons e et ih =>
      intro st st' hres hs
      by_cases hfuel : st.fuel ≤ 0
      · rw [Lib.Hyper.applyEdges.go.eq_2] at hres
        simp [hfuel] at hres
      · rw [applyEdges_go_cons e et st hfuel] at hres
        exact ih (applyOneSt e st) st' hres (strictKeysKV_applyOneSt e st hs)

theorem strictKeysKV_run_loop_output (m : Lib.Hyper.Mem Bool) :
    ∀ (guard : Nat) (st : Lib.Hyper.St Bool) (p : Lib.Hyper.Pack Bool),
      StrictKeysKV st.value →
      Lib.Hyper.run.loop sameBool boolSemiring m guard st = Lib.Hyper.Ans.ok p →
      StrictKeysKV p.value := by
  intro guard
  induction guard with
  | zero =>
      intro st p hs hres
      rw [Lib.Hyper.run.loop.eq_1] at hres
      cases hres
  | succ g ih =>
      intro st p hs hres
      cases hwork : st.work with
      | nil =>
          rw [Lib.Hyper.run.loop.eq_2 sameBool boolSemiring m st (g + 1) (by simp) hwork] at hres
          cases hres
          exact hs
      | cons key rest =>
          rw [Lib.Hyper.run.loop.eq_3 sameBool boolSemiring m st g key rest hwork] at hres
          let popSt : Lib.Hyper.St Bool :=
            { st with work := rest, queued := Lib.Hyper.removeS key st.queued }
          cases happ : Lib.Hyper.applyEdges boolSemiring sameBool
            (m.fetch.byPrem (Lib.Hyper.splitKey key)) popSt with
          | stop mid =>
              simp [happ] at hres
          | go mid =>
              simp [happ] at hres
              have hpop : StrictKeysKV popSt.value := by
                exact hs
              have hmid : StrictKeysKV mid.value := by
                change Lib.Hyper.applyEdges.go boolSemiring sameBool
                  (m.fetch.byPrem (Lib.Hyper.splitKey key)) popSt = Lib.Hyper.Cont.go mid at happ
                exact strictKeysKV_applyEdges_go _ popSt mid happ hpop
              exact ih mid p hmid hres

theorem strictKeysKV_run_delta_output (m : Lib.Hyper.Mem Bool)
    (base : List (KV (Cell Bool))) (deltas : List Lib.Hyper.NQ) (fuel : Int)
    (p : Lib.Hyper.Pack Bool)
    (hcanon : StrictKeysKV base) (hfuel : ¬ fuel ≤ 0)
    (hres : Lib.Hyper.run sameBool boolSemiring true m base (Lib.Hyper.Start.delta deltas) fuel =
      Lib.Hyper.Ans.ok p) :
    StrictKeysKV p.value := by
  have hr := run_delta_eq_loop m base deltas fuel hfuel
  rw [hr] at hres
  exact strictKeysKV_run_loop_output m _ (initialSt base (Lib.Hyper.Start.delta deltas) fuel) p
    (strictKeysKV_initial_of_canonical base (Lib.Hyper.Start.delta deltas) fuel hcanon) hres


theorem strictKeysKV_run_roots_output (stable : Bool) (m : Lib.Hyper.Mem Bool)
    (base : List (KV (Cell Bool))) (roots : List Lib.Hyper.NQ) (fuel : Int)
    (p : Lib.Hyper.Pack Bool)
    (hcanon : StrictKeysKV base) (hfuel : ¬ fuel ≤ 0)
    (hcycle : (!stable && Lib.Hyper.meetsCycle m (startKeys (Lib.Hyper.Start.roots roots))) = false)
    (hres : Lib.Hyper.run sameBool boolSemiring stable m base (Lib.Hyper.Start.roots roots) fuel =
      Lib.Hyper.Ans.ok p) :
    StrictKeysKV p.value := by
  let st0 := initialSt base (Lib.Hyper.Start.roots roots) fuel
  have hcanon0 : StrictKeysKV st0.value :=
    strictKeysKV_initial_of_canonical base (Lib.Hyper.Start.roots roots) fuel hcanon
  cases hseed : Lib.Hyper.applyEdges boolSemiring sameBool m.seed st0 with
  | stop st1 =>
      have hr := run_roots_eq_refuse_of_seed_stop stable m base roots fuel st1 hfuel hcycle hseed
      rw [hr] at hres
      cases hres
  | go st1 =>
      have hcanon1 : StrictKeysKV st1.value := by
        change Lib.Hyper.applyEdges.go boolSemiring sameBool m.seed st0 = Lib.Hyper.Cont.go st1 at hseed
        exact strictKeysKV_applyEdges_go m.seed st0 st1 hseed hcanon0
      have hr := run_roots_eq_loop_of_seed_go stable m base roots fuel st1 hfuel hcycle hseed
      rw [hr] at hres
      exact strictKeysKV_run_loop_output m _ st1 p hcanon1 hres


theorem union_closure_eq_self_of_included {n : Nat}
    (E : Round2.Hypergraph.Graph n) (b c : Round2.BVec n)
    (hc : Round2.Included c (Round2.Hypergraph.closure E b)) :
    Round2.Hypergraph.union (Round2.Hypergraph.closure E b) c =
      Round2.Hypergraph.closure E b := by
  funext i
  unfold Round2.Hypergraph.union
  cases hcl : Round2.Hypergraph.closure E b i with
  | false =>
      cases hbase : c i with
      | false => rfl
      | true =>
          have ht := hc i hbase
          rw [hcl] at ht
          cases ht
  | true =>
      rfl

theorem union_closure_self {n : Nat} (E : Round2.Hypergraph.Graph n) (b : Round2.BVec n) :
    Round2.Hypergraph.union (Round2.Hypergraph.closure E b) b =
      Round2.Hypergraph.closure E b :=
  union_closure_eq_self_of_included E b b (Round2.Hypergraph.closure_base E b)

/-- Canonical cached-state bridge.  If a cached production pack value is
canonical and pointwise equal to the old closure, then reinitializing a delta
run from it has exactly the semantic initial state required by insert-only
continuation.  Here `newBase` may be any base already included in the cached
closure; in the production pin path it is the original singleton root base. -/
theorem cached_hinitial_of_closure {n : Nat} (C : Census n)
    (cached : List (KV (Cell Bool))) (deltas : List Lib.Hyper.NQ) (fuel : Int)
    (oldGraph : Round2.Hypergraph.Graph n) (oldBase newBase : Round2.BVec n)
    (hcanon : StrictKeysKV cached)
    (hprev : ∀ i, execTruth cached (C.keyAt i) =
      Round2.Hypergraph.closure oldGraph oldBase i)
    (hnewcached : Round2.Included newBase (Round2.Hypergraph.closure oldGraph oldBase)) :
    C.liftState (initialSt cached (Lib.Hyper.Start.delta deltas) fuel).value =
      Round2.Hypergraph.union (Round2.Hypergraph.closure oldGraph oldBase) newBase := by
  have hbase : hyperBase cached = cached := hyperBase_eq_self_of_strictKeysKV cached hcanon
  have hsame : C.liftState (initialSt cached (Lib.Hyper.Start.delta deltas) fuel).value =
      C.liftState cached := by
    unfold initialSt
    rw [hbase]
  rw [hsame]
  have hclosure : C.liftState cached = Round2.Hypergraph.closure oldGraph oldBase := by
    funext i
    exact hprev i
  rw [hclosure]
  exact (union_closure_eq_self_of_included oldGraph oldBase newBase hnewcached).symm

theorem execSaturated_of_closure_eq {n : Nat} (C : Census n)
    (es : List (Lib.Hyper.Edge Bool)) (value : List (KV (Cell Bool)))
    (base : Round2.BVec n)
    (hprev : ∀ i, execTruth value (C.keyAt i) =
      Round2.Hypergraph.closure (C.liftGraph es) base i) :
    ExecSaturated C es value := by
  have hstate : C.liftState value = Round2.Hypergraph.closure (C.liftGraph es) base := by
    funext i
    exact hprev i
  intro e he well hprem
  obtain ⟨hw, hcand, hhead, hpremcin⟩ := well
  have hallkeys : ((Lib.Hyper.uniquePrem e.prem).map Lib.Hyper.nqKey).all
      (fun k => execTruth value k) = true := by
    change (premKeys e).all (fun k => execTruth value k) = true at hprem
    exact hprem
  have hallliftbool : ((Lib.Hyper.uniquePrem e.prem).map C.liftNQ).all
      (C.liftState value) = true := by
    rw [← C.prem_all_eq_liftState value (Lib.Hyper.uniquePrem e.prem) hpremcin]
    exact hallkeys
  have hpforall : ∀ q ∈ (C.liftEdge e).prem, C.liftState value q = true := by
    exact List.all_eq_true.mp hallliftbool
  rw [hstate] at hpforall
  have hmemlift : C.liftEdge e ∈ C.liftGraph es := by
    unfold Census.liftGraph
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  have hclosed := (Round2.Hypergraph.closure_closed (C.liftGraph es) base).2
    (C.liftEdge e) hmemlift hpforall
  have hin : execTruth value (Lib.Hyper.nqKey e.head) =
      C.liftState value (C.liftNQ e.head) :=
    C.execTruth_inCensus value e.head hhead
  rw [hin]
  rw [hstate]
  exact hclosed

theorem keyList_go_eq {α : Type} :
    ∀ (acc : List String) (rest : List (KV α)),
      Lib.Hyper.keyList.go acc rest = acc.reverse ++ rest.map (fun x => x.k)
  | acc, [] => by
      rw [Lib.Hyper.keyList.go.eq_1, reverse_eq_list_reverse]
      simp
  | acc, x :: xs => by
      rw [Lib.Hyper.keyList.go.eq_2]
      rw [keyList_go_eq (x.k :: acc) xs]
      rw [List.reverse_cons]
      rw [List.append_assoc]
      rfl

theorem keyList_eq_map {α : Type} (m : List (KV α)) :
    Lib.Hyper.keyList m = m.map (fun x => x.k) := by
  unfold Lib.Hyper.keyList
  rw [keyList_go_eq]
  rfl

theorem mem_keyList_iff {α : Type} (k : String) (m : List (KV α)) :
    k ∈ Lib.Hyper.keyList m ↔ ∃ row ∈ m, row.k = k := by
  rw [keyList_eq_map]
  constructor
  · intro hk
    rcases List.mem_map.mp hk with ⟨row, hrow, hrowk⟩
    exact ⟨row, hrow, hrowk⟩
  · intro h
    rcases h with ⟨row, hrow, hrowk⟩
    exact List.mem_map.mpr ⟨row, hrow, hrowk⟩

theorem strictKeysKV_keyList {α : Type} (m : List (KV α)) :
    StrictKeysKV m → List.Pairwise (fun a b => a < b) (Lib.Hyper.keyList m) := by
  intro hs
  rw [keyList_eq_map]
  exact List.Pairwise.map (fun x : KV α => x.k) (fun x y h => h) hs

theorem memS_of_mem_sorted :
    ∀ (k : String) (xs : List String),
      List.Pairwise (fun a b => a < b) xs → k ∈ xs → Lib.Hyper.memS k xs = true
  | k, [], _, hk => by cases hk
  | k, x :: xs, hs, hk => by
      unfold Lib.Hyper.memS
      rcases List.mem_cons.mp hk with hkx | hrest
      · subst x
        simp
      · by_cases hxk : x == k
        · rw [if_pos hxk]
        · rw [if_neg hxk]
          have hlt : x < k := by
            exact (List.pairwise_cons.mp hs).1 k hrest
          rw [if_pos hlt]
          exact memS_of_mem_sorted k xs (List.Pairwise.tail hs) hrest

theorem lookupQ_some_mem {α : Type} (k : String) (m : List (KV α)) (v : α) :
    Lib.OrderedMap.lookupQ k m = some v → ∃ row ∈ m, row.k = k := by
  induction m with
  | nil =>
      intro h
      cases h
  | cons x xs ih =>
      intro h
      unfold Lib.OrderedMap.lookupQ at h
      by_cases hxk : x.k == k
      · rw [if_pos hxk] at h
        exact ⟨x, List.mem_cons_self x xs, beq_iff_eq.mp hxk⟩
      · rw [if_neg hxk] at h
        by_cases hlt : x.k < k
        · rw [if_pos hlt] at h
          rcases ih h with ⟨row, hrow, hrowk⟩
          exact ⟨row, List.mem_cons_of_mem x hrow, hrowk⟩
        · rw [if_neg hlt] at h
          cases h

theorem truthVisible_initial_canonical (base : List (KV (Cell Bool)))
    (start : Lib.Hyper.Start) (fuel : Int)
    (hcanon : StrictKeysKV base) :
    TruthVisible (initialSt base start fuel) := by
  intro k hk
  have hbaseeq : hyperBase base = base := hyperBase_eq_self_of_strictKeysKV base hcanon
  unfold initialSt at hk ⊢
  rw [hbaseeq] at hk ⊢
  unfold execTruth Lib.Hyper.weightAt at hk
  cases hlook : Lib.OrderedMap.lookupQ k base with
  | none =>
      rw [hlook] at hk
      cases hk
  | some cell =>
      rcases lookupQ_some_mem k base cell hlook with ⟨row, hrow, hrowk⟩
      have hmem : k ∈ Lib.Hyper.keyList base := by
        rw [mem_keyList_iff]
        exact ⟨row, hrow, hrowk⟩
      exact memS_of_mem_sorted k _ (strictKeysKV_keyList base hcanon) hmem

end BuildProof


namespace PinProof

open Lib.OrderedMap
open Lib.Hyper

/-- The node kind used by `hyper/Closure.rsd` for the real package-pin graph. -/
def pinKind : String := "module"

/-- A package-pin node, exactly as constructed by `hyper/Closure.rsd`. -/
def pinNQ (q : String) : Lib.Hyper.NQ :=
  { kind := pinKind, q := q }

/-- One unary package dependency edge: owner is the premise, target the head. -/
def pinEdge (owner target : String) : Lib.Hyper.Edge Bool :=
  { head := pinNQ target, prem := [pinNQ owner], w := true }

/-- The singleton true base cell used for one package-closure root. -/
def pinBase (root : String) : List (KV (Lib.Hyper.Cell Bool)) :=
  [{ k := nqKey (pinNQ root), v := { nq := pinNQ root, w := true } }]

abbrev pq (q : String) : Lib.Hyper.NQ := Hyper.Semiring.pq q
abbrev boolS : Lib.Hyper.Semiring Bool := Hyper.Semiring.boolS
abbrev sameB (a b : Bool) : Bool := Hyper.Semiring.sameB a b
abbrev baseCell (root : Lib.Hyper.NQ) (w : Bool) : List (KV (Lib.Hyper.Cell Bool)) :=
  [{ k := Lib.Hyper.nqKey root, v := { nq := root, w := w } }]

/-- Production full-memory edge list: `hyper/semiring.rsd` with the empty drop set. -/
def hyperEdges (pins : Array Hyper.Semiring.Pin) : List (Lib.Hyper.Edge Bool) :=
  Hyper.Semiring.hyperEdges pins (Std.HashSet.empty 0)

theorem pinEdge_candidatePrem (owner target : String) :
    Lib.Hyper.candidatePrem (pinEdge owner target) = false := rfl


theorem strictKeysKV_pinBase (root : String) : BuildProof.StrictKeysKV (pinBase root) := by
  unfold pinBase
  exact BuildProof.strictKeysKV_singleton _

theorem pinBase_hyperBase_singleton (root : String) :
    hyperBase (pinBase root) = pinBase root := by
  unfold hyperBase pinBase
  have hs : stableSortQ (fun (p : KV (Lib.Hyper.Cell Bool)) => p.k)
      [{ k := nqKey (pinNQ root), v := { nq := pinNQ root, w := true } }] =
      [{ k := nqKey (pinNQ root), v := { nq := pinNQ root, w := true } }] := by
    unfold stableSortQ
    rw [stableSortQ.sort.eq_3]
    exact Nat.noConfusion
  rw [hs]
  unfold collapse
  rw [collapse.go.eq_3, collapse.go.eq_1]
  rfl

theorem truthVisible_initial_pinBase_singleton (root : String) (fuel : Int) :
    TruthVisible (initialSt (pinBase root) (Lib.Hyper.Start.roots [pinNQ root]) fuel) := by
  intro k hk
  have hb := pinBase_hyperBase_singleton root
  unfold initialSt at hk ⊢
  rw [hb] at hk ⊢
  unfold pinBase at hk ⊢
  unfold keyList
  rw [keyList.go.eq_2, keyList.go.eq_1]
  simp [execTruth, weightAt, lookupQ] at hk
  simp [memS]
  by_cases h : nqKey (pinNQ root) = k
  · exact h
  · simp [h] at hk

theorem collapseS_singleton (k : String) : Lib.Hyper.collapseS [k] = [k] := by
  unfold Lib.Hyper.collapseS
  have hs : stableSortQ (fun (s : String) => s) [k] = [k] := by
    unfold stableSortQ
    rw [stableSortQ.sort.eq_3]
    exact Nat.noConfusion
  rw [hs]
  unfold dedupeSorted
  rw [dedupeSorted.go.eq_2, dedupeSorted.go.eq_1]
  rfl

theorem uniquePrem_singleton (p : Lib.Hyper.NQ) : Lib.Hyper.uniquePrem [p] = [p] := by
  unfold Lib.Hyper.uniquePrem
  rw [Lib.Hyper.uniquePrem.go.eq_2]
  rw [if_neg (by intro h; exact Bool.noConfusion h)]
  rw [Lib.Hyper.uniquePrem.go.eq_1]
  rfl

theorem premKeys_pinEdge (owner target : String) :
    premKeys (pinEdge owner target) = [nqKey (pinNQ owner)] := by
  unfold premKeys pinEdge
  rw [uniquePrem_singleton]
  rfl

theorem startKeys_pin_singleton (root : String) :
    startKeys (Lib.Hyper.Start.roots [pinNQ root]) = [nqKey (pinNQ root)] := by
  unfold startKeys
  change Lib.Hyper.collapseS [nqKey (pinNQ root)] = [nqKey (pinNQ root)]
  exact collapseS_singleton _

theorem pin_root_key_eq_of_initial_true (root k : String) (fuel : Int)
    (hk : execTruth (initialSt (pinBase root) (Lib.Hyper.Start.roots [pinNQ root]) fuel).value k = true) :
    nqKey (pinNQ root) = k := by
  have hb := pinBase_hyperBase_singleton root
  unfold initialSt at hk
  rw [hb] at hk
  simp [pinBase, execTruth, weightAt, lookupQ] at hk
  by_cases h : nqKey (pinNQ root) = k
  · exact h
  · simp [h] at hk

/-- Unary package edges as a list of `(owner, target)` pairs.  This is the
list-level shape of the `Array Hyper.Semiring.Pin` fold used by `hyper/Closure.rsd`. -/
def pinPairsEdges (ps : List (String × String)) : List (Lib.Hyper.Edge Bool) :=
  ps.map fun p => pinEdge p.1 p.2

theorem truePremisesInWork_pinPairs (ps : List (String × String)) (root : String) (fuel : Int) :
    TruePremisesInWork (pinPairsEdges ps)
      (initialSt (pinBase root) (Lib.Hyper.Start.roots [pinNQ root]) fuel) := by
  intro e he k hk htrue
  unfold pinPairsEdges at he
  rcases List.mem_map.mp he with ⟨pair, hpair, heq⟩
  subst e
  rw [premKeys_pinEdge] at hk
  have hkowner : k = nqKey (pinNQ pair.1) := by
    simpa using hk
  subst k
  have hroot := pin_root_key_eq_of_initial_true root (nqKey (pinNQ pair.1)) fuel htrue
  unfold initialSt
  rw [startKeys_pin_singleton]
  rw [hroot]
  simp

theorem pinEdgeWell {n : Nat} (C : Census n) (owner target : String)
    (htarget : C.inCensus (nqKey (pinNQ target)))
    (howner : C.inCensus (nqKey (pinNQ owner))) :
    EdgeWell C (pinEdge owner target) := by
  constructor
  · rfl
  constructor
  · exact pinEdge_candidatePrem owner target
  constructor
  · exact htarget
  · intro p hp
    unfold pinEdge at hp
    rw [uniquePrem_singleton] at hp
    have hpq : p = pinNQ owner := by
      simpa using hp
    subst p
    exact howner

theorem edgesWell_pinPairs {n : Nat} (C : Census n) (ps : List (String × String))
    (hcover : ∀ pair ∈ ps,
      C.inCensus (nqKey (pinNQ pair.1)) ∧ C.inCensus (nqKey (pinNQ pair.2))) :
    EdgesWell C (pinPairsEdges ps) := by
  intro e he
  unfold pinPairsEdges at he
  rcases List.mem_map.mp he with ⟨pair, hpair, heq⟩
  subst e
  obtain ⟨howner, htarget⟩ := hcover pair hpair
  exact pinEdgeWell C pair.1 pair.2 htarget howner

/-- Raw keys of one root and every endpoint of a unary pin-pair graph. -/
def pinRawKeys (ps : List (String × String)) (root : String) : List String :=
  nqKey (pinNQ root) :: ps.flatMap (fun pair => [nqKey (pinNQ pair.1), nqKey (pinNQ pair.2)])

/-- Deduplicated enumeration of the finite pin-graph census. -/
def pinKeys (ps : List (String × String)) (root : String) : List String :=
  (pinRawKeys ps root).eraseDups

theorem pinKeys_ne_nil (ps : List (String × String)) (root : String) :
    pinKeys ps root ≠ [] := by
  intro h
  have hraw : nqKey (pinNQ root) ∈ pinRawKeys ps root := by
    unfold pinRawKeys
    exact List.mem_cons_self _ _
  have hdup : nqKey (pinNQ root) ∈ pinKeys ps root :=
    (List.mem_eraseDups _ _).mpr hraw
  rw [h] at hdup
  cases hdup

/-- The finite census of the real pin-graph shape: the root plus every edge
endpoint, deduplicated by core `eraseDups`. -/
def pinCensus (ps : List (String × String)) (root : String) :
    Census (pinKeys ps root).length :=
  censusOfKeys (pinKeys ps root) (pinKeys_ne_nil ps root) (List.nodup_eraseDups _)

theorem pinCensus_inCensus_of_mem_raw (ps : List (String × String)) (root key : String)
    (hk : key ∈ pinRawKeys ps root) :
    (pinCensus ps root).inCensus key := by
  have hkd : key ∈ pinKeys ps root := (List.mem_eraseDups key _).mpr hk
  rcases List.mem_iff_get.mp hkd with ⟨i, hi⟩
  exact ⟨i, hi⟩

theorem pinCensus_pair_cover (ps : List (String × String)) (root : String)
    (pair : String × String) (hpair : pair ∈ ps) :
    (pinCensus ps root).inCensus (nqKey (pinNQ pair.1)) ∧
      (pinCensus ps root).inCensus (nqKey (pinNQ pair.2)) := by
  have hfowner : nqKey (pinNQ pair.1) ∈ ps.flatMap
      (fun pair => [nqKey (pinNQ pair.1), nqKey (pinNQ pair.2)]) := by
    rw [List.mem_flatMap]
    exact ⟨pair, hpair, by simp⟩
  have hftarget : nqKey (pinNQ pair.2) ∈ ps.flatMap
      (fun pair => [nqKey (pinNQ pair.1), nqKey (pinNQ pair.2)]) := by
    rw [List.mem_flatMap]
    exact ⟨pair, hpair, by simp⟩
  have howner : nqKey (pinNQ pair.1) ∈ pinRawKeys ps root := by
    unfold pinRawKeys
    exact List.mem_cons_of_mem _ hfowner
  have htarget : nqKey (pinNQ pair.2) ∈ pinRawKeys ps root := by
    unfold pinRawKeys
    exact List.mem_cons_of_mem _ hftarget
  exact ⟨pinCensus_inCensus_of_mem_raw ps root _ howner,
    pinCensus_inCensus_of_mem_raw ps root _ htarget⟩

/-- `EdgesWell` for the concrete pin-caller shape, with no coverage
hypothesis: coverage is discharged by `pinCensus` itself. -/
theorem edgesWell_pinPairs_pinCensus (ps : List (String × String)) (root : String) :
    EdgesWell (pinCensus ps root) (pinPairsEdges ps) := by
  apply edgesWell_pinPairs
  intro pair hpair
  exact pinCensus_pair_cover ps root pair hpair

/-- Concrete Boolean package-closure refinement for the unary pin-edge shape
used by `hyper/Closure.rsd`.  Positive fuel and a successful run remain the
theorem scope; the unstable-cycle guard is definitional because this caller
passes `stable = true`. -/
theorem run_roots_closure_pinPairs (ps : List (String × String)) (root : String)
    (fuel : Int) (p : Lib.Hyper.Pack Bool)
    (hfuel : ¬ fuel ≤ 0)
    (hres : Lib.Hyper.run sameBool boolSemiring true
      (Lib.Hyper.memOf (Lib.Hyper.build (pinPairsEdges ps)))
      (pinBase root) (Lib.Hyper.Start.roots [pinNQ root]) fuel = Lib.Hyper.Ans.ok p) :
    ∀ i, execTruth p.value ((pinCensus ps root).keyAt i) =
      Round2.Hypergraph.closure ((pinCensus ps root).liftGraph (pinPairsEdges ps))
        ((pinCensus ps root).liftState
          (initialSt (pinBase root) (Lib.Hyper.Start.roots [pinNQ root]) fuel).value) i := by
  exact BuildProof.run_roots_closure_build (pinCensus ps root) (pinPairsEdges ps)
    true (pinBase root) [pinNQ root] fuel p
    hfuel
    rfl
    (edgesWell_pinPairs_pinCensus ps root)
    (truePremisesInWork_pinPairs ps root fuel)
    (truthVisible_initial_pinBase_singleton root fuel)
    hres

/-- Row-oriented `(owner, targets)` pairs, in input order.  This is the list
form of the `Array Hyper.Semiring.Pin` export consumed by `hyper/Closure.rsd`. -/
def pinRowPairs (rows : List (String × List String)) : List (String × String) :=
  rows.flatMap fun row => row.2.map fun target => (row.1, target)

/-- The exact list-level nested-fold edge construction used by the package
closure caller: for each row, fold its targets and cons one unary edge. -/
def pinRowsEdges (rows : List (String × List String)) : List (Lib.Hyper.Edge Bool) :=
  rows.foldl (fun acc row =>
    row.2.foldl (fun acc target => pinEdge row.1 target :: acc) acc) []

theorem foldl_cons_reverse {α β : Type} (f : α → β) :
    ∀ (xs : List α) (acc : List β),
      xs.foldl (fun acc x => f x :: acc) acc = (xs.map f).reverse ++ acc
  | [], acc => by simp
  | x :: xs, acc => by
      change xs.foldl (fun acc x => f x :: acc) (f x :: acc) =
        ((x :: xs).map f).reverse ++ acc
      rw [foldl_cons_reverse f xs (f x :: acc)]
      simp [List.reverse_cons]

theorem foldl_pin_step_map (row : String) :
    ∀ (targets : List String) (acc : List (Lib.Hyper.Edge Bool)),
      targets.foldl (fun acc target => pinEdge row target :: acc) acc =
        (targets.map fun target => (row, target)).foldl
          (fun acc pair => pinEdge pair.1 pair.2 :: acc) acc
  | [], acc => rfl
  | target :: targets, acc => by
      change targets.foldl (fun acc target => pinEdge row target :: acc)
          (pinEdge row target :: acc) =
        ((row, target) :: targets.map fun target => (row, target)).foldl
          (fun acc pair => pinEdge pair.1 pair.2 :: acc) acc
      rw [foldl_pin_step_map row targets (pinEdge row target :: acc)]
      rfl

theorem pinRowsEdges_foldl_eq_flatten :
    ∀ (rows : List (String × List String)) (acc : List (Lib.Hyper.Edge Bool)),
      rows.foldl (fun acc row =>
        row.2.foldl (fun acc target => pinEdge row.1 target :: acc) acc) acc =
        (pinRowPairs rows).foldl (fun acc pair => pinEdge pair.1 pair.2 :: acc) acc
  | [], acc => rfl
  | row :: rows, acc => by
      change rows.foldl (fun acc row =>
          row.2.foldl (fun acc target => pinEdge row.1 target :: acc) acc)
          (row.2.foldl (fun acc target => pinEdge row.1 target :: acc) acc) = _
      rw [pinRowsEdges_foldl_eq_flatten rows]
      unfold pinRowPairs
      rw [List.flatMap_cons]
      rw [List.foldl_append]
      rw [foldl_pin_step_map]

theorem pinRowsEdges_eq_pinPairsEdges_reverse (rows : List (String × List String)) :
    pinRowsEdges rows = pinPairsEdges (pinRowPairs rows).reverse := by
  unfold pinRowsEdges
  rw [pinRowsEdges_foldl_eq_flatten rows []]
  rw [foldl_cons_reverse]
  simp [pinPairsEdges]

/-- Concrete package-closure refinement for the row/nested-fold edge list.
The only remaining run hypotheses are positive fuel and `Ans.ok`; edge
well-formedness, initial true-premises-in-work, initial truth-visibility, and
the stable-cycle guard are discharged. -/
theorem run_roots_closure_pinRows (rows : List (String × List String)) (root : String)
    (fuel : Int) (p : Lib.Hyper.Pack Bool)
    (hfuel : ¬ fuel ≤ 0)
    (hres : Lib.Hyper.run sameBool boolSemiring true
      (Lib.Hyper.memOf (Lib.Hyper.build (pinRowsEdges rows)))
      (pinBase root) (Lib.Hyper.Start.roots [pinNQ root]) fuel = Lib.Hyper.Ans.ok p) :
    ∀ i, execTruth p.value ((pinCensus ((pinRowPairs rows).reverse) root).keyAt i) =
      Round2.Hypergraph.closure
        ((pinCensus ((pinRowPairs rows).reverse) root).liftGraph (pinRowsEdges rows))
        ((pinCensus ((pinRowPairs rows).reverse) root).liftState
          (initialSt (pinBase root) (Lib.Hyper.Start.roots [pinNQ root]) fuel).value) i := by
  let ps := (pinRowPairs rows).reverse
  have hshape : pinRowsEdges rows = pinPairsEdges ps := by
    exact pinRowsEdges_eq_pinPairsEdges_reverse rows
  have hres' : Lib.Hyper.run sameBool boolSemiring true
      (Lib.Hyper.memOf (Lib.Hyper.build (pinPairsEdges ps)))
      (pinBase root) (Lib.Hyper.Start.roots [pinNQ root]) fuel = Lib.Hyper.Ans.ok p := by
    rw [hshape] at hres
    exact hres
  have hout := run_roots_closure_pinPairs ps root fuel p hfuel hres'
  have hgraph : (pinCensus ps root).liftGraph (pinPairsEdges ps) =
      (pinCensus ps root).liftGraph (pinRowsEdges rows) := by
    rw [← hshape]
  intro i
  have houti := hout i
  rw [hgraph] at houti
  exact houti

/-- Rows extracted from the production `Array Hyper.Semiring.Pin` export. -/
def rowsOfPins (pins : Array Hyper.Semiring.Pin) : List (String × List String) :=
  pins.toList.map fun p => (p.q, p.edges.toList)

/-- Rows extracted after the production `drop` filter. -/
def rowsOfPinsDrop (pins : Array Hyper.Semiring.Pin) (drop : Std.HashSet String) :
    List (String × List String) :=
  pins.toList.map fun p => (p.q, p.edges.toList.filter fun t => !(drop.contains t))

theorem foldl_pin_step_filter (row : String) (drop : Std.HashSet String)
    (targets : List String) :
    ∀ (acc : List (Lib.Hyper.Edge Bool)),
      targets.foldl (fun acc target =>
        if drop.contains target then acc else pinEdge row target :: acc) acc =
        (targets.filter fun target => !(drop.contains target)).foldl
          (fun acc target => pinEdge row target :: acc) acc := by
  induction targets with
  | nil =>
      intro acc
      rfl
  | cons target targets ih =>
      intro acc
      cases hd : drop.contains target
      · rw [List.filter_cons, hd]
        simp [List.foldl, hd]
        exact ih (pinEdge row target :: acc)
      · rw [List.filter_cons, hd]
        simp [List.foldl, hd]
        exact ih acc


theorem foldl_spins_edges_eq_rows (drop : Std.HashSet String) :
    ∀ (ps : List Hyper.Semiring.Pin) (acc : List (Lib.Hyper.Edge Bool)),
      ps.foldl (fun acc p =>
        p.edges.toList.foldl (fun acc t =>
          if drop.contains t then acc else
            ({ head := Hyper.Semiring.pq t, prem := [Hyper.Semiring.pq p.q], w := true } : Lib.Hyper.Edge Bool) :: acc) acc) acc =
        (ps.map fun p => (p.q, p.edges.toList.filter fun t => !(drop.contains t))).foldl
          (fun acc row => row.2.foldl (fun acc target => pinEdge row.1 target :: acc) acc) acc
  | [], acc => rfl
  | p :: ps, acc => by
      let acc1 := p.edges.toList.foldl (fun acc t =>
        if drop.contains t then acc else
          ({ head := Hyper.Semiring.pq t, prem := [Hyper.Semiring.pq p.q], w := true } : Lib.Hyper.Edge Bool) :: acc) acc
      have hstep : acc1 = (p.edges.toList.filter fun t => !(drop.contains t)).foldl
          (fun acc target => pinEdge p.q target :: acc) acc := by
        unfold acc1
        exact foldl_pin_step_filter p.q drop p.edges.toList acc
      change ps.foldl (fun acc p =>
          p.edges.toList.foldl (fun acc t =>
            if drop.contains t then acc else
              ({ head := Hyper.Semiring.pq t, prem := [Hyper.Semiring.pq p.q], w := true } : Lib.Hyper.Edge Bool) :: acc) acc) acc1 =
        (ps.map fun p => (p.q, p.edges.toList.filter fun t => !(drop.contains t))).foldl
          (fun acc row => row.2.foldl (fun acc target => pinEdge row.1 target :: acc) acc)
          ((p.edges.toList.filter fun t => !(drop.contains t)).foldl
            (fun acc target => pinEdge p.q target :: acc) acc)
      rw [← hstep]
      exact foldl_spins_edges_eq_rows drop ps acc1

theorem semiringHyperEdges_eq_pinRowsEdgesDrop (pins : Array Hyper.Semiring.Pin) (drop : Std.HashSet String) :
    Hyper.Semiring.hyperEdges pins drop = pinRowsEdges (rowsOfPinsDrop pins drop) := by
  unfold Hyper.Semiring.hyperEdges pinRowsEdges rowsOfPinsDrop
  simp [Array.foldl_eq_foldl_toList]
  apply foldl_spins_edges_eq_rows

theorem filter_empty_drop (targets : List String) :
    targets.filter (fun t => !((Std.HashSet.empty 0 : Std.HashSet String).contains t)) = targets := by
  simp [Std.HashSet.contains_empty]

theorem rowsOfPinsDrop_empty (pins : Array Hyper.Semiring.Pin) :
    rowsOfPinsDrop pins (Std.HashSet.empty 0) = rowsOfPins pins := by
  unfold rowsOfPinsDrop rowsOfPins
  simp [filter_empty_drop]

/-- The production full-memory `hyperEdges` array fold is exactly the row
nested-fold shape proved above. -/
theorem hyperEdges_eq_pinRowsEdges (pins : Array Hyper.Semiring.Pin) :
    hyperEdges pins = pinRowsEdges (rowsOfPins pins) := by
  unfold hyperEdges
  rw [semiringHyperEdges_eq_pinRowsEdgesDrop]
  rw [rowsOfPinsDrop_empty]

/-- Concrete refinement theorem for the real package-pin caller in
`hyper/Closure.rsd`: `hyperEdges pins`, one singleton true root base cell,
`Start.roots`, `stable = true`, `boolS`, and `sameB`.  Positive fuel and a
successful run remain explicit; the caller-shape obligations are discharged. -/
theorem run_roots_closure_hyperPins (pins : Array Hyper.Semiring.Pin) (root : String)
    (fuel : Int) (p : Lib.Hyper.Pack Bool)
    (hfuel : ¬ fuel ≤ 0)
    (hres : Lib.Hyper.fixpoint sameB boolS true
      (Lib.Hyper.memOf (Lib.Hyper.build (hyperEdges pins)))
      (baseCell (pq root) true) (Lib.Hyper.Start.roots [pq root]) fuel = Lib.Hyper.Ans.ok p) :
    ∀ i, execTruth p.value ((pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) root).keyAt i) =
      Round2.Hypergraph.closure
        ((pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) root).liftGraph (hyperEdges pins))
        ((pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) root).liftState
          (initialSt (pinBase root) (Lib.Hyper.Start.roots [pinNQ root]) fuel).value) i := by
  let rows := rowsOfPins pins
  have hshape : hyperEdges pins = pinRowsEdges rows := hyperEdges_eq_pinRowsEdges pins
  have hresrun : Lib.Hyper.run sameBool boolSemiring true
      (Lib.Hyper.memOf (Lib.Hyper.build (hyperEdges pins)))
      (pinBase root) (Lib.Hyper.Start.roots [pinNQ root]) fuel = Lib.Hyper.Ans.ok p := by
    change Lib.Hyper.run sameBool boolSemiring true
      (Lib.Hyper.memOf (Lib.Hyper.build (hyperEdges pins)))
      (pinBase root) (Lib.Hyper.Start.roots [pinNQ root]) fuel = Lib.Hyper.Ans.ok p
    exact hres
  rw [hshape] at hresrun
  have hout := run_roots_closure_pinRows rows root fuel p hfuel hresrun
  intro i
  have houti := hout i
  rw [← hshape] at houti
  exact houti

theorem mem_pinRowsEdges {e : Lib.Hyper.Edge Bool} {rows : List (String × List String)} :
    e ∈ pinRowsEdges rows ↔
      ∃ row target, row ∈ rows ∧ target ∈ row.2 ∧ e = pinEdge row.1 target := by
  constructor
  · intro he
    rw [pinRowsEdges_eq_pinPairsEdges_reverse] at he
    unfold pinPairsEdges at he
    rcases List.mem_map.mp he with ⟨pair, hpair, heq⟩
    rw [List.mem_reverse] at hpair
    unfold pinRowPairs at hpair
    rw [List.mem_flatMap] at hpair
    rcases hpair with ⟨row, hrow, htargetpair⟩
    rw [List.mem_map] at htargetpair
    rcases htargetpair with ⟨target, htarget, hpaireq⟩
    subst pair
    exact ⟨row, target, hrow, htarget, heq.symm⟩
  · intro h
    rcases h with ⟨row, target, hrow, htarget, heq⟩
    rw [pinRowsEdges_eq_pinPairsEdges_reverse]
    unfold pinPairsEdges
    rw [List.mem_map]
    refine ⟨(row.1, target), ?_, heq.symm⟩
    rw [List.mem_reverse]
    unfold pinRowPairs
    rw [List.mem_flatMap]
    refine ⟨row, hrow, ?_⟩
    rw [List.mem_map]
    exact ⟨target, htarget, rfl⟩

theorem pinRowsEdges_drop_subgraph (pins : Array Hyper.Semiring.Pin) (drop : Std.HashSet String) :
    ∀ e ∈ pinRowsEdges (rowsOfPinsDrop pins drop), e ∈ pinRowsEdges (rowsOfPins pins) := by
  intro e he
  rw [mem_pinRowsEdges] at he ⊢
  rcases he with ⟨row, target, hrow, htarget, heq⟩
  unfold rowsOfPinsDrop at hrow
  rcases List.mem_map.mp hrow with ⟨p, hp, hroweq⟩
  subst row
  rw [List.mem_filter] at htarget
  refine ⟨(p.q, p.edges.toList), target, ?_, htarget.1, heq⟩
  have hpmem : (p.q, p.edges.toList) ∈ rowsOfPins pins := by
    unfold rowsOfPins
    rw [List.mem_map]
    exact ⟨p, hp, rfl⟩
  exact hpmem

theorem mem_liftGraph_of_mem_edges {n : Nat} (C : Census n)
    {es1 es2 : List (Lib.Hyper.Edge Bool)}
    (hsub : ∀ e ∈ es1, e ∈ es2) :
    ∀ x ∈ C.liftGraph es1, x ∈ C.liftGraph es2 := by
  intro x hx
  unfold Census.liftGraph at hx ⊢
  rw [List.mem_map] at hx ⊢
  rcases hx with ⟨e, he, hxeq⟩
  exact ⟨e, hsub e he, hxeq⟩

theorem mem_foldl_append_if {α β : Type} [BEq β] (x : β) (f : α → β) (cond : α → Bool) :
    ∀ (ps : List α) (acc : List β),
      x ∈ ps.foldl (fun acc p => if cond p then acc ++ [f p] else acc) acc ↔
        x ∈ acc ∨ ∃ p ∈ ps, cond p = true ∧ x = f p := by
  intro ps
  induction ps with
  | nil =>
      intro acc
      simp
  | cons p ps ih =>
      intro acc
      by_cases hp : cond p = true
      · rw [List.foldl_cons]
        rw [if_pos hp]
        rw [ih (acc ++ [f p])]
        constructor
        · intro h
          rcases h with hacc | hrest
          · rw [List.mem_append] at hacc
            rcases hacc with hacc | hf
            · exact Or.inl hacc
            · have hx : x = f p := by
                simpa using hf
              exact Or.inr ⟨p, List.mem_cons_self p ps, hp, hx⟩
          · rcases hrest with ⟨q, hq, hqcond, hxq⟩
            exact Or.inr ⟨q, List.mem_cons_of_mem p hq, hqcond, hxq⟩
        · intro h
          rcases h with hacc | hex
          · exact Or.inl (List.mem_append_left _ hacc)
          · rcases hex with ⟨q, hq, hqcond, hxq⟩
            rcases List.mem_cons.mp hq with hqp | hqps
            · subst q
              exact Or.inl (by
                rw [List.mem_append]
                exact Or.inr (by simp [hxq]))
            · exact Or.inr ⟨q, hqps, hqcond, hxq⟩
      · have hpfalse : cond p = false := Bool.of_not_eq_true hp
        rw [List.foldl_cons]
        rw [if_neg hp]
        rw [ih acc]
        constructor
        · intro h
          rcases h with hacc | hrest
          · exact Or.inl hacc
          · rcases hrest with ⟨q, hq, hqcond, hxq⟩
            exact Or.inr ⟨q, List.mem_cons_of_mem p hq, hqcond, hxq⟩
        · intro h
          rcases h with hacc | hex
          · exact Or.inl hacc
          · rcases hex with ⟨q, hq, hqcond, hxq⟩
            rcases List.mem_cons.mp hq with hqp | hqps
            · subst q
              rw [hpfalse] at hqcond
              cases hqcond
            · exact Or.inr ⟨q, hqps, hqcond, hxq⟩

theorem mem_ownersOf (pins : Array Hyper.Semiring.Pin) (miss : Std.HashSet String) (q : String) :
    q ∈ Hyper.Semiring.ownersOf pins miss ↔
      ∃ p ∈ pins.toList, p.q = q ∧ ∃ t ∈ p.edges.toList, miss.contains t = true := by
  unfold Hyper.Semiring.ownersOf
  rw [Array.foldl_eq_foldl_toList]
  have hfold := mem_foldl_append_if (q) (fun p : Hyper.Semiring.Pin => p.q)
    (fun p : Hyper.Semiring.Pin => p.edges.any fun t => miss.contains t) pins.toList []
  rw [hfold]
  constructor
  · intro h
    rcases h with hnil | hex
    · cases hnil
    · rcases hex with ⟨p, hp, hany, hq⟩
      rw [Array.any_eq_true] at hany
      rcases hany with ⟨i, hi⟩
      refine ⟨p, hp, hq.symm, ⟨p.edges[i], ?_, hi⟩⟩
      exact Array.getElem_mem_toList _ _
  · intro h
    rcases h with ⟨p, hp, hq, t, ht, hmisst⟩
    refine Or.inr ⟨p, hp, ?_, hq.symm⟩
    rw [Array.any_eq_true]
    rcases List.mem_iff_getElem.mp ht with ⟨i, hilt, hi⟩
    refine ⟨⟨i, by rw [← Array.length_toList]; exact hilt⟩, ?_⟩
    have hltarr : i < p.edges.size := by
      rw [← Array.length_toList]
      exact hilt
    rw [Array.getElem_fin_eq_getElem_toList p.edges ⟨i, hltarr⟩]
    change miss.contains p.edges.toList[i] = true
    rw [hi]
    exact hmisst

theorem mem_pinRowsEdges_rowsOfPins {pins : Array Hyper.Semiring.Pin} {e : Lib.Hyper.Edge Bool} :
    e ∈ pinRowsEdges (rowsOfPins pins) ↔
      ∃ p target, p ∈ pins.toList ∧ target ∈ p.edges.toList ∧ e = pinEdge p.q target := by
  rw [mem_pinRowsEdges]
  constructor
  · intro h
    rcases h with ⟨row, target, hrow, htarget, heq⟩
    unfold rowsOfPins at hrow
    rcases List.mem_map.mp hrow with ⟨p, hp, hroweq⟩
    subst row
    exact ⟨p, target, hp, htarget, heq⟩
  · intro h
    rcases h with ⟨p, target, hp, htarget, heq⟩
    refine ⟨(p.q, p.edges.toList), target, ?_, htarget, heq⟩
    unfold rowsOfPins
    exact List.mem_map.mpr ⟨p, hp, rfl⟩

theorem mem_pinRowsEdges_rowsOfPinsDrop {pins : Array Hyper.Semiring.Pin} {miss : Std.HashSet String}
    {e : Lib.Hyper.Edge Bool} :
    e ∈ pinRowsEdges (rowsOfPinsDrop pins miss) ↔
      ∃ p target, p ∈ pins.toList ∧ target ∈ p.edges.toList ∧
        miss.contains target = false ∧ e = pinEdge p.q target := by
  rw [mem_pinRowsEdges]
  constructor
  · intro h
    rcases h with ⟨row, target, hrow, htarget, heq⟩
    unfold rowsOfPinsDrop at hrow
    rcases List.mem_map.mp hrow with ⟨p, hp, hroweq⟩
    subst row
    rw [List.mem_filter] at htarget
    exact ⟨p, target, hp, htarget.1, Bool.of_not_eq_true (by
      intro htrue
      rw [htrue] at htarget
      exact Bool.noConfusion htarget.2), heq⟩
  · intro h
    rcases h with ⟨p, target, hp, htarget, hmiss, heq⟩
    refine ⟨(p.q, p.edges.toList.filter fun t => !(miss.contains t)), target, ?_, ?_, heq⟩
    · unfold rowsOfPinsDrop
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    · rw [List.mem_filter]
      exact ⟨htarget, by rw [hmiss]; rfl⟩

theorem edgesWell_bareRows_pinCensus_full (pins : Array Hyper.Semiring.Pin)
    (miss : Std.HashSet String) (root : String) :
    EdgesWell (pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) root)
      (pinRowsEdges (rowsOfPinsDrop pins miss)) := by
  let rowsFull := rowsOfPins pins
  let psFull := (pinRowPairs rowsFull).reverse
  let C := pinCensus psFull root
  have hshapefull : pinRowsEdges rowsFull = pinPairsEdges psFull :=
    pinRowsEdges_eq_pinPairsEdges_reverse rowsFull
  have hwellfull : EdgesWell C (pinRowsEdges rowsFull) := by
    rw [hshapefull]
    exact edgesWell_pinPairs_pinCensus psFull root
  intro e he
  exact hwellfull e (pinRowsEdges_drop_subgraph pins miss e he)

/-- Roots closure for the production bare graph (`hyperEdges pins miss`), but
indexed in the full-graph census.  This common census is required for the
insert-only continuation theorem. -/
theorem run_roots_closure_semiringPins_drop (pins : Array Hyper.Semiring.Pin)
    (miss : Std.HashSet String) (root : String) (fuel : Int) (p : Lib.Hyper.Pack Bool)
    (hfuel : ¬ fuel ≤ 0)
    (hres : Lib.Hyper.fixpoint Hyper.Semiring.sameB Hyper.Semiring.boolS true
      (Lib.Hyper.memOf (Lib.Hyper.build (Hyper.Semiring.hyperEdges pins miss)))
      [Hyper.Semiring.factB root] (Lib.Hyper.Start.roots [Hyper.Semiring.pq root]) fuel =
        Lib.Hyper.Ans.ok p) :
    ∀ i, execTruth p.value ((pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) root).keyAt i) =
      Round2.Hypergraph.closure
        ((pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) root).liftGraph
          (pinRowsEdges (rowsOfPinsDrop pins miss)))
        ((pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) root).liftState
          (initialSt (pinBase root) (Lib.Hyper.Start.roots [pinNQ root]) fuel).value) i := by
  let rowsBare := rowsOfPinsDrop pins miss
  let psBare := (pinRowPairs rowsBare).reverse
  let rowsFull := rowsOfPins pins
  let psFull := (pinRowPairs rowsFull).reverse
  let C := pinCensus psFull root
  have hshapehyper : Hyper.Semiring.hyperEdges pins miss = pinRowsEdges rowsBare :=
    semiringHyperEdges_eq_pinRowsEdgesDrop pins miss
  have hrowpairs : pinRowsEdges rowsBare = pinPairsEdges psBare :=
    pinRowsEdges_eq_pinPairsEdges_reverse rowsBare
  have hresrun : Lib.Hyper.run sameBool boolSemiring true
      (Lib.Hyper.memOf (Lib.Hyper.build (pinPairsEdges psBare)))
      (pinBase root) (Lib.Hyper.Start.roots [pinNQ root]) fuel = Lib.Hyper.Ans.ok p := by
    have hres0 : Lib.Hyper.run sameBool boolSemiring true
        (Lib.Hyper.memOf (Lib.Hyper.build (Hyper.Semiring.hyperEdges pins miss)))
        (pinBase root) (Lib.Hyper.Start.roots [pinNQ root]) fuel = Lib.Hyper.Ans.ok p := by
      change Lib.Hyper.run sameBool boolSemiring true
        (Lib.Hyper.memOf (Lib.Hyper.build (Hyper.Semiring.hyperEdges pins miss)))
        (pinBase root) (Lib.Hyper.Start.roots [pinNQ root]) fuel = Lib.Hyper.Ans.ok p
      exact hres
    rw [hshapehyper, hrowpairs] at hres0
    exact hres0
  have hedges : EdgesWell C (pinPairsEdges psBare) := by
    rw [← hrowpairs]
    exact edgesWell_bareRows_pinCensus_full pins miss root
  have hout := BuildProof.run_roots_closure_build C (pinPairsEdges psBare)
    true (pinBase root) [pinNQ root] fuel p
    hfuel rfl hedges
    (truePremisesInWork_pinPairs psBare root fuel)
    (truthVisible_initial_pinBase_singleton root fuel)
    hresrun
  intro i
  have houti := hout i
  rw [← hrowpairs] at houti
  exact houti

/-- Exact production wake-owner list from `hyper/semiring.rsd`. -/
def productionWake (pins : Array Hyper.Semiring.Pin) (miss : Std.HashSet String)
    (reached : List String) : List String :=
  (Hyper.Semiring.ownersOf pins miss).filter fun owner => reached.contains owner

/-- Exact production delta-node list: wake owners mapped by `pq`. -/
def productionDeltas (pins : Array Hyper.Semiring.Pin) (miss : Std.HashSet String)
    (reached : List String) : List Lib.Hyper.NQ :=
  (productionWake pins miss reached).map Hyper.Semiring.pq

/-- Initial semi-naive invariant for the production wake list.  The only
non-pin-graph input is `reached_complete`: every true module owner in the
cached state occurs in the production `trueQs` result.  This is isolated here
because Lean 4.14's `Array.qsort` is a partial opaque definition with no
membership specification. -/
theorem satInv_initial_productionWake {n : Nat} (C : Census n)
    (pins : Array Hyper.Semiring.Pin) (miss : Std.HashSet String)
    (cached : List (KV (Lib.Hyper.Cell Bool))) (reached : List String) (fuel : Int)
    (hcanon : BuildProof.StrictKeysKV cached)
    (hsat : ExecSaturated C (pinRowsEdges (rowsOfPinsDrop pins miss)) cached)
    (reached_complete : ∀ q, execTruth cached (nqKey (pinNQ q)) = true →
      reached.contains q = true) :
    SatInv C (pinRowsEdges (rowsOfPins pins))
      (initialSt cached (Lib.Hyper.Start.delta (productionDeltas pins miss reached)) fuel) := by
  let st0 := initialSt cached (Lib.Hyper.Start.delta (productionDeltas pins miss reached)) fuel
  have hvalue : st0.value = cached := by
    unfold st0 initialSt
    exact BuildProof.hyperBase_eq_self_of_strictKeysKV cached hcanon
  intro e he well hc
  change edgeContrib e st0 = true at hc
  change execTruth st0.value (nqKey e.head) = true ∨ Pending st0 e
  rcases (mem_pinRowsEdges_rowsOfPins.mp he) with ⟨p, target, hp, htarget, heq⟩
  subst e
  have hall0 : (premKeys (pinEdge p.q target)).all (fun k => execTruth st0.value k) = true := by
    rw [← edgeContrib_eq_premKeys_all (pinEdge p.q target) st0 well.1]
    exact hc
  rw [premKeys_pinEdge] at hall0
  have howner0 : execTruth st0.value (nqKey (pinNQ p.q)) = true := by
    simpa using hall0
  have hownercached : execTruth cached (nqKey (pinNQ p.q)) = true := by
    rw [← hvalue]
    exact howner0
  by_cases hhead : execTruth st0.value (nqKey (pinEdge p.q target).head) = true
  · exact Or.inl hhead
  · have hheadfalse : execTruth st0.value (nqKey (pinEdge p.q target).head) = false :=
      Bool.of_not_eq_true hhead
    have hmiss : miss.contains target = true := by
      cases hmcases : miss.contains target with
      | false =>
          have hbare : pinEdge p.q target ∈ pinRowsEdges (rowsOfPinsDrop pins miss) := by
            rw [mem_pinRowsEdges_rowsOfPinsDrop]
            exact ⟨p, target, hp, htarget, hmcases, rfl⟩
          have hallcached0 : (premKeys (pinEdge p.q target)).all (fun k => execTruth cached k) = true := by
            rw [premKeys_pinEdge]
            simpa [hvalue] using hall0
          have hheadcached : execTruth cached (nqKey (pinEdge p.q target).head) = true :=
            hsat (pinEdge p.q target) hbare well hallcached0
          have hheadst : execTruth st0.value (nqKey (pinEdge p.q target).head) = true := by
            rw [hvalue]
            exact hheadcached
          rw [hheadst] at hheadfalse
          cases hheadfalse
      | true =>
          rfl
    have hownerin : p.q ∈ Hyper.Semiring.ownersOf pins miss := by
      rw [mem_ownersOf]
      exact ⟨p, hp, rfl, target, htarget, hmiss⟩
    have hreached : reached.contains p.q = true := reached_complete p.q hownercached
    have hwake : p.q ∈ productionWake pins miss reached := by
      unfold productionWake
      rw [List.mem_filter]
      exact ⟨hownerin, hreached⟩
    have hdelta : Hyper.Semiring.pq p.q ∈ productionDeltas pins miss reached := by
      unfold productionDeltas
      exact List.mem_map.mpr ⟨p.q, hwake, rfl⟩
    have hkwork : nqKey (pinNQ p.q) ∈ st0.work := by
      change nqKey (pinNQ p.q) ∈ startKeys (Lib.Hyper.Start.delta (productionDeltas pins miss reached))
      rw [BuildProof.mem_startKeys_delta_iff]
      refine ⟨Hyper.Semiring.pq p.q, hdelta, ?_⟩
      rfl
    refine Or.inr ⟨nqKey (pinNQ p.q), ?_, howner0, hkwork⟩
    rw [premKeys_pinEdge]
    exact List.mem_cons_self _ _

theorem pinRowsEdges_drop_liftGraph_subgraph (pins : Array Hyper.Semiring.Pin) (drop : Std.HashSet String)
    (root : String) :
    ∀ x ∈ (pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) root).liftGraph
        (pinRowsEdges (rowsOfPinsDrop pins drop)),
      x ∈ (pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) root).liftGraph
        (pinRowsEdges (rowsOfPins pins)) := by
  exact mem_liftGraph_of_mem_edges _ (pinRowsEdges_drop_subgraph pins drop)

theorem deltaEdges_pinPairs (ps : List (String × String)) :
    deltaEdges (pinPairsEdges ps) = pinPairsEdges ps := by
  unfold deltaEdges
  rw [List.filter_eq_self]
  intro e he
  unfold pinPairsEdges at he
  rcases List.mem_map.mp he with ⟨pair, hpair, heq⟩
  subst e
  unfold pinEdge
  rw [uniquePrem_singleton]
  rfl

theorem deltaEdges_pinRowsEdges (rows : List (String × List String)) :
    deltaEdges (pinRowsEdges rows) = pinRowsEdges rows := by
  rw [pinRowsEdges_eq_pinPairsEdges_reverse]
  exact deltaEdges_pinPairs _

theorem deltaEdges_hyperEdges (pins : Array Hyper.Semiring.Pin) :
    deltaEdges (hyperEdges pins) = hyperEdges pins := by
  rw [hyperEdges_eq_pinRowsEdges]
  exact deltaEdges_pinRowsEdges _

/-- Concrete `Start.delta` refinement for the row/nested-fold pin graph.
`EdgesWell` and finite census coverage are discharged.  The two state
preconditions are the exact incremental input contract: every initially true
premise must be awake in the delta worklist, and initially true cells must be
visible in `got`. -/
theorem run_delta_closure_pinRows (rows : List (String × List String)) (censusRoot : String)
    (base : List (KV (Lib.Hyper.Cell Bool))) (deltas : List Lib.Hyper.NQ)
    (fuel : Int) (p : Lib.Hyper.Pack Bool)
    (hfuel : ¬ fuel ≤ 0)
    (premcover : TruePremisesInWork (pinRowsEdges rows)
      (initialSt base (Lib.Hyper.Start.delta deltas) fuel))
    (cover : TruthVisible (initialSt base (Lib.Hyper.Start.delta deltas) fuel))
    (hres : Lib.Hyper.run sameBool boolSemiring true
      (Lib.Hyper.memOf (Lib.Hyper.build (pinRowsEdges rows)))
      base (Lib.Hyper.Start.delta deltas) fuel = Lib.Hyper.Ans.ok p) :
    ∀ i, execTruth p.value ((pinCensus ((pinRowPairs rows).reverse) censusRoot).keyAt i) =
      Round2.Hypergraph.closure
        ((pinCensus ((pinRowPairs rows).reverse) censusRoot).liftGraph (pinRowsEdges rows))
        ((pinCensus ((pinRowPairs rows).reverse) censusRoot).liftState
          (initialSt base (Lib.Hyper.Start.delta deltas) fuel).value) i := by
  let ps := (pinRowPairs rows).reverse
  let st0 := initialSt base (Lib.Hyper.Start.delta deltas) fuel
  have hshape : pinRowsEdges rows = pinPairsEdges ps := pinRowsEdges_eq_pinPairsEdges_reverse rows
  have hres' : Lib.Hyper.run sameBool boolSemiring true
      (Lib.Hyper.memOf (Lib.Hyper.build (pinPairsEdges ps)))
      base (Lib.Hyper.Start.delta deltas) fuel = Lib.Hyper.Ans.ok p := by
    rw [hshape] at hres
    exact hres
  have premcoverpairs : TruePremisesInWork (pinPairsEdges ps) st0 := by
    rw [← hshape]
    exact premcover
  have premcoverdelta : TruePremisesInWork (deltaEdges (pinPairsEdges ps)) st0 := by
    rw [deltaEdges_pinPairs]
    exact premcoverpairs
  have hout := BuildProof.run_delta_closure_build (pinCensus ps censusRoot) (pinPairsEdges ps)
    base deltas fuel p hfuel (edgesWell_pinPairs_pinCensus ps censusRoot) premcoverdelta cover hres'
  intro i
  have houti := hout i
  rw [deltaEdges_pinPairs] at houti
  rw [← hshape] at houti
  exact houti

/-- Concrete `Start.delta` refinement for the production `hyperEdges pins`
array-fold caller. -/
theorem run_delta_closure_hyperPins (pins : Array Hyper.Semiring.Pin) (censusRoot : String)
    (base : List (KV (Lib.Hyper.Cell Bool))) (deltas : List Lib.Hyper.NQ)
    (fuel : Int) (p : Lib.Hyper.Pack Bool)
    (hfuel : ¬ fuel ≤ 0)
    (premcover : TruePremisesInWork (hyperEdges pins)
      (initialSt base (Lib.Hyper.Start.delta deltas) fuel))
    (cover : TruthVisible (initialSt base (Lib.Hyper.Start.delta deltas) fuel))
    (hres : Lib.Hyper.fixpoint sameB boolS true
      (Lib.Hyper.memOf (Lib.Hyper.build (hyperEdges pins)))
      base (Lib.Hyper.Start.delta deltas) fuel = Lib.Hyper.Ans.ok p) :
    ∀ i, execTruth p.value ((pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) censusRoot).keyAt i) =
      Round2.Hypergraph.closure
        ((pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) censusRoot).liftGraph (hyperEdges pins))
        ((pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) censusRoot).liftState
          (initialSt base (Lib.Hyper.Start.delta deltas) fuel).value) i := by
  let rows := rowsOfPins pins
  have hshape : hyperEdges pins = pinRowsEdges rows := hyperEdges_eq_pinRowsEdges pins
  have hresrun : Lib.Hyper.run sameBool boolSemiring true
      (Lib.Hyper.memOf (Lib.Hyper.build (hyperEdges pins)))
      base (Lib.Hyper.Start.delta deltas) fuel = Lib.Hyper.Ans.ok p := by
    change Lib.Hyper.run sameBool boolSemiring true
      (Lib.Hyper.memOf (Lib.Hyper.build (hyperEdges pins)))
      base (Lib.Hyper.Start.delta deltas) fuel = Lib.Hyper.Ans.ok p
    exact hres
  rw [hshape] at hresrun
  have premcoverrows : TruePremisesInWork (pinRowsEdges rows)
      (initialSt base (Lib.Hyper.Start.delta deltas) fuel) := by
    rw [← hshape]
    exact premcover
  have hout := run_delta_closure_pinRows rows censusRoot base deltas fuel p hfuel
    premcoverrows cover hresrun
  intro i
  have houti := hout i
  rw [← hshape] at houti
  exact houti


/-- Direct-`SatInv` production pin delta theorem.  This is the correct
incremental continuation contract: each enabled edge is either already true at
its head or has a true premise awake. -/
theorem run_delta_closure_hyperPins_sat (pins : Array Hyper.Semiring.Pin) (censusRoot : String)
    (base : List (KV (Lib.Hyper.Cell Bool))) (deltas : List Lib.Hyper.NQ)
    (fuel : Int) (p : Lib.Hyper.Pack Bool)
    (hfuel : ¬ fuel ≤ 0)
    (sat0 : SatInv (pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) censusRoot)
      (hyperEdges pins) (initialSt base (Lib.Hyper.Start.delta deltas) fuel))
    (cover : TruthVisible (initialSt base (Lib.Hyper.Start.delta deltas) fuel))
    (hres : Lib.Hyper.fixpoint sameB boolS true
      (Lib.Hyper.memOf (Lib.Hyper.build (hyperEdges pins)))
      base (Lib.Hyper.Start.delta deltas) fuel = Lib.Hyper.Ans.ok p) :
    ∀ i, execTruth p.value ((pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) censusRoot).keyAt i) =
      Round2.Hypergraph.closure
        ((pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) censusRoot).liftGraph (hyperEdges pins))
        ((pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) censusRoot).liftState
          (initialSt base (Lib.Hyper.Start.delta deltas) fuel).value) i := by
  let rows := rowsOfPins pins
  let ps := (pinRowPairs rows).reverse
  let st0 := initialSt base (Lib.Hyper.Start.delta deltas) fuel
  let C := pinCensus ps censusRoot
  have hshape : hyperEdges pins = pinRowsEdges rows := hyperEdges_eq_pinRowsEdges pins
  have hrowpairs : pinRowsEdges rows = pinPairsEdges ps := pinRowsEdges_eq_pinPairsEdges_reverse rows
  have hresrun : Lib.Hyper.run sameBool boolSemiring true
      (Lib.Hyper.memOf (Lib.Hyper.build (pinPairsEdges ps)))
      base (Lib.Hyper.Start.delta deltas) fuel = Lib.Hyper.Ans.ok p := by
    have hres0 : Lib.Hyper.run sameBool boolSemiring true
        (Lib.Hyper.memOf (Lib.Hyper.build (hyperEdges pins)))
        base (Lib.Hyper.Start.delta deltas) fuel = Lib.Hyper.Ans.ok p := by
      change Lib.Hyper.run sameBool boolSemiring true
        (Lib.Hyper.memOf (Lib.Hyper.build (hyperEdges pins)))
        base (Lib.Hyper.Start.delta deltas) fuel = Lib.Hyper.Ans.ok p
      exact hres
    rw [hshape, hrowpairs] at hres0
    exact hres0
  have satrows : SatInv C (pinRowsEdges rows) st0 := by
    rw [← hshape]
    exact sat0
  have satpairs : SatInv C (pinPairsEdges ps) st0 := by
    rw [← hrowpairs]
    exact satrows
  have satdelta : SatInv C (deltaEdges (pinPairsEdges ps)) st0 := by
    rw [deltaEdges_pinPairs]
    exact satpairs
  have hout := BuildProof.run_delta_closure_build_sat C (pinPairsEdges ps)
    base deltas fuel p hfuel (edgesWell_pinPairs_pinCensus ps censusRoot) satdelta cover hresrun
  intro i
  have houti := hout i
  rw [deltaEdges_pinPairs] at houti
  rw [← hrowpairs, ← hshape] at houti
  exact houti

/-- Production pin insert-only continuation theorem.  The semantic hypothesis
`hinitial` is the exact cached-state bridge: the executable base must be the
old closure union the new base facts.  Under that bridge and the correct
wake invariant `SatInv`, continuing with `Start.delta` reaches exactly the
full recomputation closure of the inserted graph. -/
theorem run_delta_closure_insert_only_hyperPins_sat (pins : Array Hyper.Semiring.Pin) (censusRoot : String)
    (base : List (KV (Lib.Hyper.Cell Bool))) (deltas : List Lib.Hyper.NQ)
    (fuel : Int) (p : Lib.Hyper.Pack Bool)
    (oldGraph : Round2.Hypergraph.Graph ((pinKeys ((pinRowPairs (rowsOfPins pins)).reverse) censusRoot).length))
    (oldBase newBase : Round2.BVec ((pinKeys ((pinRowPairs (rowsOfPins pins)).reverse) censusRoot).length))
    (hfuel : ¬ fuel ≤ 0)
    (sat0 : SatInv (pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) censusRoot)
      (hyperEdges pins) (initialSt base (Lib.Hyper.Start.delta deltas) fuel))
    (cover : TruthVisible (initialSt base (Lib.Hyper.Start.delta deltas) fuel))
    (hsubgraph : ∀ e ∈ oldGraph,
      e ∈ (pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) censusRoot).liftGraph (hyperEdges pins))
    (hbases : Round2.Included oldBase newBase)
    (hinitial : (pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) censusRoot).liftState
      (initialSt base (Lib.Hyper.Start.delta deltas) fuel).value =
      Round2.Hypergraph.union (Round2.Hypergraph.closure oldGraph oldBase) newBase)
    (hres : Lib.Hyper.fixpoint sameB boolS true
      (Lib.Hyper.memOf (Lib.Hyper.build (hyperEdges pins)))
      base (Lib.Hyper.Start.delta deltas) fuel = Lib.Hyper.Ans.ok p) :
    ∀ i, execTruth p.value ((pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) censusRoot).keyAt i) =
      Round2.Hypergraph.closure
        ((pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) censusRoot).liftGraph (hyperEdges pins))
        newBase i := by
  intro i
  have hout := run_delta_closure_hyperPins_sat pins censusRoot base deltas fuel p hfuel sat0 cover hres i
  rw [hinitial] at hout
  rw [Round2.Hypergraph.insert_only_continuation oldGraph
    ((pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) censusRoot).liftGraph (hyperEdges pins))
    oldBase newBase hsubgraph hbases] at hout
  exact hout

theorem truePremisesInWork_pinPairs_delta (ps : List (String × String)) (root : String) (fuel : Int) :
    TruePremisesInWork (pinPairsEdges ps)
      (initialSt (pinBase root) (Lib.Hyper.Start.delta [pinNQ root]) fuel) := by
  exact truePremisesInWork_pinPairs ps root fuel

theorem truthVisible_initial_pinBase_singleton_delta (root : String) (fuel : Int) :
    TruthVisible (initialSt (pinBase root) (Lib.Hyper.Start.delta [pinNQ root]) fuel) := by
  exact truthVisible_initial_pinBase_singleton root fuel

/-- Singleton-root delta corollary.  Because pin edges are unary and the only
initially true key is the awake root, both incremental state preconditions are
also discharged here. -/
theorem run_delta_closure_pinRows_singleton (rows : List (String × List String)) (root : String)
    (fuel : Int) (p : Lib.Hyper.Pack Bool)
    (hfuel : ¬ fuel ≤ 0)
    (hres : Lib.Hyper.run sameBool boolSemiring true
      (Lib.Hyper.memOf (Lib.Hyper.build (pinRowsEdges rows)))
      (pinBase root) (Lib.Hyper.Start.delta [pinNQ root]) fuel = Lib.Hyper.Ans.ok p) :
    ∀ i, execTruth p.value ((pinCensus ((pinRowPairs rows).reverse) root).keyAt i) =
      Round2.Hypergraph.closure
        ((pinCensus ((pinRowPairs rows).reverse) root).liftGraph (pinRowsEdges rows))
        ((pinCensus ((pinRowPairs rows).reverse) root).liftState
          (initialSt (pinBase root) (Lib.Hyper.Start.delta [pinNQ root]) fuel).value) i := by
  let ps := (pinRowPairs rows).reverse
  let st0 := initialSt (pinBase root) (Lib.Hyper.Start.delta [pinNQ root]) fuel
  have hshape : pinRowsEdges rows = pinPairsEdges ps := pinRowsEdges_eq_pinPairsEdges_reverse rows
  have premcoverrows : TruePremisesInWork (pinRowsEdges rows) st0 := by
    rw [hshape]
    exact truePremisesInWork_pinPairs_delta ps root fuel
  exact run_delta_closure_pinRows rows root (pinBase root) [pinNQ root] fuel p hfuel
    premcoverrows (truthVisible_initial_pinBase_singleton_delta root fuel) hres


/-- Production `hyperEdges` singleton-delta corollary: positive fuel and a
successful run are the only remaining hypotheses. -/
theorem run_delta_closure_hyperPins_singleton (pins : Array Hyper.Semiring.Pin) (root : String)
    (fuel : Int) (p : Lib.Hyper.Pack Bool)
    (hfuel : ¬ fuel ≤ 0)
    (hres : Lib.Hyper.fixpoint sameB boolS true
      (Lib.Hyper.memOf (Lib.Hyper.build (hyperEdges pins)))
      (baseCell (pq root) true) (Lib.Hyper.Start.delta [pq root]) fuel = Lib.Hyper.Ans.ok p) :
    ∀ i, execTruth p.value ((pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) root).keyAt i) =
      Round2.Hypergraph.closure
        ((pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) root).liftGraph (hyperEdges pins))
        ((pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) root).liftState
          (initialSt (pinBase root) (Lib.Hyper.Start.delta [pinNQ root]) fuel).value) i := by
  let rows := rowsOfPins pins
  have hshape : hyperEdges pins = pinRowsEdges rows := hyperEdges_eq_pinRowsEdges pins
  have hresrun : Lib.Hyper.run sameBool boolSemiring true
      (Lib.Hyper.memOf (Lib.Hyper.build (hyperEdges pins)))
      (pinBase root) (Lib.Hyper.Start.delta [pinNQ root]) fuel = Lib.Hyper.Ans.ok p := by
    change Lib.Hyper.run sameBool boolSemiring true
      (Lib.Hyper.memOf (Lib.Hyper.build (hyperEdges pins)))
      (pinBase root) (Lib.Hyper.Start.delta [pinNQ root]) fuel = Lib.Hyper.Ans.ok p
    exact hres
  rw [hshape] at hresrun
  have hout := run_delta_closure_pinRows_singleton rows root fuel p hfuel hresrun
  intro i
  have houti := hout i
  rw [← hshape] at houti
  exact houti


/-- Production insert-only continuation for one root.  Every ingredient is
discharged from the two executable runs except `trueQs_complete`, which is
kept explicit and named narrowly: it is exactly the missing membership
specification of Lean 4.14's opaque partial `Array.qsort` used by production
`trueQs`. -/
theorem run_delta_insert_only_production_conditional
    (pins : Array Hyper.Semiring.Pin) (miss : Std.HashSet String) (root : String)
    (fuel : Int) (p0 p : Lib.Hyper.Pack Bool)
    (hfuel : ¬ fuel ≤ 0)
    (hresbare : Lib.Hyper.fixpoint Hyper.Semiring.sameB Hyper.Semiring.boolS true
      (Lib.Hyper.memOf (Lib.Hyper.build (Hyper.Semiring.hyperEdges pins miss)))
      [Hyper.Semiring.factB root] (Lib.Hyper.Start.roots [Hyper.Semiring.pq root]) fuel =
        Lib.Hyper.Ans.ok p0)
    (trueQs_complete : ∀ q, execTruth p0.value (nqKey (pinNQ q)) = true →
      (Hyper.Semiring.trueQs p0.value).contains q = true)
    (hresdelta : Lib.Hyper.fixpoint sameB boolS true
      (Lib.Hyper.memOf (Lib.Hyper.build (hyperEdges pins)))
      p0.value (Lib.Hyper.Start.delta (productionDeltas pins miss (Hyper.Semiring.trueQs p0.value))) fuel =
        Lib.Hyper.Ans.ok p) :
    ∀ i, execTruth p.value ((pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) root).keyAt i) =
      Round2.Hypergraph.closure
        ((pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) root).liftGraph (hyperEdges pins))
        ((pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) root).liftState
          (initialSt (pinBase root) (Lib.Hyper.Start.roots [pinNQ root]) fuel).value) i := by
  let rowsFull := rowsOfPins pins
  let rowsBare := rowsOfPinsDrop pins miss
  let psFull := (pinRowPairs rowsFull).reverse
  let C := pinCensus psFull root
  let deltas := productionDeltas pins miss (Hyper.Semiring.trueQs p0.value)
  let oldBase := C.liftState (initialSt (pinBase root) (Lib.Hyper.Start.roots [pinNQ root]) fuel).value
  let oldGraph := C.liftGraph (pinRowsEdges rowsBare)
  have hprev : ∀ i, execTruth p0.value (C.keyAt i) =
      Round2.Hypergraph.closure oldGraph oldBase i := by
    exact run_roots_closure_semiringPins_drop pins miss root fuel p0 hfuel hresbare
  have hresbarerun : Lib.Hyper.run sameBool boolSemiring true
      (Lib.Hyper.memOf (Lib.Hyper.build (Hyper.Semiring.hyperEdges pins miss)))
      (pinBase root) (Lib.Hyper.Start.roots [pinNQ root]) fuel = Lib.Hyper.Ans.ok p0 := by
    change Lib.Hyper.run sameBool boolSemiring true
      (Lib.Hyper.memOf (Lib.Hyper.build (Hyper.Semiring.hyperEdges pins miss)))
      (pinBase root) (Lib.Hyper.Start.roots [pinNQ root]) fuel = Lib.Hyper.Ans.ok p0
    exact hresbare
  have hcanon : BuildProof.StrictKeysKV p0.value :=
    BuildProof.strictKeysKV_run_roots_output true
      (Lib.Hyper.memOf (Lib.Hyper.build (Hyper.Semiring.hyperEdges pins miss)))
      (pinBase root) [pinNQ root] fuel p0
      (strictKeysKV_pinBase root) hfuel rfl hresbarerun
  have hsat : ExecSaturated C (pinRowsEdges rowsBare) p0.value :=
    BuildProof.execSaturated_of_closure_eq C (pinRowsEdges rowsBare) p0.value oldBase hprev
  have sat0rows : SatInv C (pinRowsEdges rowsFull)
      (initialSt p0.value (Lib.Hyper.Start.delta deltas) fuel) :=
    satInv_initial_productionWake C pins miss p0.value (Hyper.Semiring.trueQs p0.value) fuel
      hcanon hsat trueQs_complete
  have hshapefull : hyperEdges pins = pinRowsEdges rowsFull := hyperEdges_eq_pinRowsEdges pins
  have sat0 : SatInv C (hyperEdges pins)
      (initialSt p0.value (Lib.Hyper.Start.delta deltas) fuel) := by
    rw [hshapefull]
    exact sat0rows
  have cover : TruthVisible (initialSt p0.value (Lib.Hyper.Start.delta deltas) fuel) :=
    BuildProof.truthVisible_initial_canonical p0.value (Lib.Hyper.Start.delta deltas) fuel hcanon
  have hsubgraph : ∀ e ∈ oldGraph, e ∈ C.liftGraph (hyperEdges pins) := by
    intro e he
    have hrows : e ∈ C.liftGraph (pinRowsEdges rowsFull) := by
      exact pinRowsEdges_drop_liftGraph_subgraph pins miss root e he
    rw [hshapefull]
    exact hrows
  have hbases : Round2.Included oldBase oldBase := by
    intro i hi
    exact hi
  have hnewcached : Round2.Included oldBase (Round2.Hypergraph.closure oldGraph oldBase) :=
    Round2.Hypergraph.closure_base oldGraph oldBase
  have hinitial : C.liftState (initialSt p0.value (Lib.Hyper.Start.delta deltas) fuel).value =
      Round2.Hypergraph.union (Round2.Hypergraph.closure oldGraph oldBase) oldBase :=
    BuildProof.cached_hinitial_of_closure C p0.value deltas fuel oldGraph oldBase oldBase
      hcanon hprev hnewcached
  exact run_delta_closure_insert_only_hyperPins_sat pins root p0.value deltas fuel p
    oldGraph oldBase oldBase hfuel sat0 cover hsubgraph hbases hinitial hresdelta

open Lib.OrderedMap
open Lib.Hyper

def PinCellsCoherent (m : List (KV (Cell Bool))) : Prop :=
  ∀ row ∈ m, row.k = nqKey row.v.nq ∧ row.v.nq.kind = pinKind

theorem pinNQ_eq_of_nqKey_eq_kind {x : Lib.Hyper.NQ} {q : String}
    (hkind : x.kind = pinKind) (hkey : nqKey x = nqKey (pinNQ q)) : x = pinNQ q := by
  cases x with
  | mk kind xq =>
      change kind = pinKind at hkind
      have hchars : kind.toList ++ [keySep] ++ xq.toList =
          pinKind.toList ++ [keySep] ++ q.toList := by
        exact congrArg String.toList hkey
      rw [hkind] at hchars
      rw [List.append_assoc, List.append_assoc] at hchars
      have htail : [keySep] ++ xq.toList = [keySep] ++ q.toList :=
        List.append_cancel_left hchars
      have hqchars : xq.toList = q.toList := List.append_cancel_left htail
      have hq : xq = q := String.ext hqchars
      subst kind
      subst xq
      rfl


theorem pinCellsCoherent_pinBase (root : String) : PinCellsCoherent (pinBase root) := by
  intro row hrow
  unfold pinBase at hrow
  rcases List.mem_singleton.mp hrow with rfl
  exact ⟨rfl, rfl⟩

theorem pinCellsCoherent_insertKV (k : String) (cell : Cell Bool)
    (hk : k = nqKey cell.nq) (hkind : cell.nq.kind = pinKind) :
    ∀ (m : List (KV (Cell Bool))), PinCellsCoherent m → PinCellsCoherent (insertKV k cell m) := by
  intro m hm row hrow
  rcases BuildProof.mem_insertKV_cases k cell m hrow with hnew | hold
  · subst row
    exact ⟨hk, hkind⟩
  · exact hm row hold

theorem pinCellsCoherent_putV (k : String) (cell : Cell Bool)
    (hk : k = nqKey cell.nq) (hkind : cell.nq.kind = pinKind)
    (m : List (KV (Cell Bool))) :
    PinCellsCoherent m → PinCellsCoherent (Lib.Hyper.putV k cell m) := by
  intro hm
  rw [putV_eq_insertKV]
  exact pinCellsCoherent_insertKV k cell hk hkind m hm

theorem pinCellsCoherent_applyOneSt (e : Lib.Hyper.Edge Bool) (st : Lib.Hyper.St Bool)
    (hheadkind : e.head.kind = pinKind) (hs : PinCellsCoherent st.value) :
    PinCellsCoherent (applyOneSt e st).value := by
  unfold applyOneSt
  by_cases hc : edgeChanged e st = true
  · simp [hc]
    exact pinCellsCoherent_putV (nqKey e.head) { nq := e.head, w := edgeNew e st }
      rfl hheadkind _ hs
  · simp [hc]
    exact hs


open Lib.OrderedMap
open Lib.Hyper

theorem pinCellsCoherent_applyEdges_go :
    ∀ (batch : List (Lib.Hyper.Edge Bool)) (st st' : Lib.Hyper.St Bool),
      Lib.Hyper.applyEdges.go boolSemiring sameBool batch st = Lib.Hyper.Cont.go st' →
      (∀ e ∈ batch, e.head.kind = pinKind) →
      PinCellsCoherent st.value → PinCellsCoherent st'.value := by
  intro batch
  induction batch with
  | nil =>
      intro st st' hres hb hs
      rw [Lib.Hyper.applyEdges.go.eq_1] at hres
      have hst : st = st' := Lib.Hyper.Cont.go.inj hres
      subst st'
      exact hs
  | cons e et ih =>
      intro st st' hres hb hs
      by_cases hfuel : st.fuel ≤ 0
      · rw [Lib.Hyper.applyEdges.go.eq_2] at hres
        simp [hfuel] at hres
      · rw [applyEdges_go_cons e et st hfuel] at hres
        exact ih (applyOneSt e st) st' hres
          (by intro x hx; exact hb x (List.mem_cons_of_mem e hx))
          (pinCellsCoherent_applyOneSt e st (hb e (List.mem_cons_self e et)) hs)

theorem pinCellsCoherent_run_loop_output (m : Lib.Hyper.Mem Bool)
    (hfetchkind : ∀ q e, e ∈ m.fetch.byPrem q → e.head.kind = pinKind) :
    ∀ (guard : Nat) (st : Lib.Hyper.St Bool) (p : Lib.Hyper.Pack Bool),
      PinCellsCoherent st.value →
      Lib.Hyper.run.loop sameBool boolSemiring m guard st = Lib.Hyper.Ans.ok p →
      PinCellsCoherent p.value := by
  intro guard
  induction guard with
  | zero =>
      intro st p hs hres
      rw [Lib.Hyper.run.loop.eq_1] at hres
      cases hres
  | succ g ih =>
      intro st p hs hres
      cases hwork : st.work with
      | nil =>
          rw [Lib.Hyper.run.loop.eq_2 sameBool boolSemiring m st (g + 1) (by simp) hwork] at hres
          cases hres
          exact hs
      | cons key rest =>
          rw [Lib.Hyper.run.loop.eq_3 sameBool boolSemiring m st g key rest hwork] at hres
          let popSt : Lib.Hyper.St Bool :=
            { st with work := rest, queued := Lib.Hyper.removeS key st.queued }
          cases happ : Lib.Hyper.applyEdges boolSemiring sameBool
            (m.fetch.byPrem (Lib.Hyper.splitKey key)) popSt with
          | stop mid =>
              simp [happ] at hres
          | go mid =>
              simp [happ] at hres
              have hmid : PinCellsCoherent mid.value := by
                change Lib.Hyper.applyEdges.go boolSemiring sameBool
                  (m.fetch.byPrem (Lib.Hyper.splitKey key)) popSt = Lib.Hyper.Cont.go mid at happ
                exact pinCellsCoherent_applyEdges_go _ popSt mid happ
                  (by intro e he; exact hfetchkind _ e he) hs
              exact ih mid p hmid hres

theorem pinCellsCoherent_run_roots_pin_output (m : Lib.Hyper.Mem Bool)
    (root : String) (fuel : Int) (p : Lib.Hyper.Pack Bool)
    (hseednil : m.seed = [])
    (hfetchkind : ∀ q e, e ∈ m.fetch.byPrem q → e.head.kind = pinKind)
    (hfuel : ¬ fuel ≤ 0)
    (hres : Lib.Hyper.run sameBool boolSemiring true m (pinBase root)
      (Lib.Hyper.Start.roots [pinNQ root]) fuel = Lib.Hyper.Ans.ok p) :
    PinCellsCoherent p.value := by
  let st0 := initialSt (pinBase root) (Lib.Hyper.Start.roots [pinNQ root]) fuel
  cases hseed : Lib.Hyper.applyEdges boolSemiring sameBool m.seed st0 with
  | stop st1 =>
      have hr := run_roots_eq_refuse_of_seed_stop true m (pinBase root) [pinNQ root] fuel st1 hfuel rfl hseed
      rw [hr] at hres
      cases hres
  | go st1 =>
      have hst1eq : st1 = st0 := by
        rw [hseednil] at hseed
        change Lib.Hyper.applyEdges.go boolSemiring sameBool [] st0 = Lib.Hyper.Cont.go st1 at hseed
        rw [Lib.Hyper.applyEdges.go.eq_1] at hseed
        exact (Lib.Hyper.Cont.go.inj hseed).symm
      have hcoher1 : PinCellsCoherent st1.value := by
        rw [hst1eq]
        change PinCellsCoherent (initialSt (pinBase root) (Lib.Hyper.Start.roots [pinNQ root]) fuel).value
        unfold initialSt
        rw [BuildProof.hyperBase_eq_self_of_strictKeysKV (pinBase root) (strictKeysKV_pinBase root)]
        exact pinCellsCoherent_pinBase root
      have hr := run_roots_eq_loop_of_seed_go true m (pinBase root) [pinNQ root] fuel st1 hfuel rfl hseed
      rw [hr] at hres
      exact pinCellsCoherent_run_loop_output m hfetchkind _ st1 p hcoher1 hres

theorem pinEdge_head_kind (owner target : String) :
    (pinEdge owner target).head.kind = pinKind := rfl

theorem pinRowsEdges_head_kind (rows : List (String × List String)) :
    ∀ e ∈ pinRowsEdges rows, e.head.kind = pinKind := by
  intro e he
  rcases (mem_pinRowsEdges (e := e) (rows := rows)).mp he with ⟨row, target, hrow, htarget, heq⟩
  subst e
  rfl

theorem emptyPrem_pinRowsEdges_nil (rows : List (String × List String)) :
    Lib.Hyper.emptyPrem (pinRowsEdges rows) = [] := by
  cases h : Lib.Hyper.emptyPrem (pinRowsEdges rows) with
  | nil => rfl
  | cons e et =>
      have hmem : e ∈ Lib.Hyper.emptyPrem (pinRowsEdges rows) := by
        rw [h]
        exact List.mem_cons_self e et
      rcases (BuildProof.mem_emptyPrem (pinRowsEdges rows) e).mp hmem with ⟨he, hprem⟩
      rcases (mem_pinRowsEdges (e := e) (rows := rows)).mp he with ⟨row, target, hrow, htarget, heq⟩
      subst e
      cases hprem

theorem pin_build_seed_nil (rows : List (String × List String)) :
    (Lib.Hyper.memOf (Lib.Hyper.build (pinRowsEdges rows))).seed = [] := by
  change Lib.Hyper.emptyPrem (pinRowsEdges rows) = []
  exact emptyPrem_pinRowsEdges_nil rows

theorem pin_build_fetch_head_kind (rows : List (String × List String)) :
    ∀ q e, e ∈ (Lib.Hyper.memOf (Lib.Hyper.build (pinRowsEdges rows))).fetch.byPrem q →
      e.head.kind = pinKind := by
  intro q e hmem
  rcases BuildProof.build_byPrem_sound (pinRowsEdges rows) q e hmem with ⟨he, _⟩
  exact pinRowsEdges_head_kind rows e he

/-- Unsorted production true-row projection, before the terminating merge sort. -/
def trueRowQs (value : List (KV (Cell Bool))) : List String :=
  value.foldl (init := []) fun acc row =>
    if row.v.w then acc ++ [row.v.nq.q] else acc

theorem mem_trueRowQs (q : String) (value : List (KV (Cell Bool))) :
    q ∈ trueRowQs value ↔ ∃ row ∈ value, row.v.w = true ∧ q = row.v.nq.q := by
  unfold trueRowQs
  rw [mem_foldl_append_if q (fun row : KV (Cell Bool) => row.v.nq.q)
    (fun row : KV (Cell Bool) => row.v.w) value []]
  simp

theorem mem_trueQs_iff (q : String) (value : List (KV (Cell Bool))) :
    q ∈ Hyper.Semiring.trueQs value ↔ q ∈ trueRowQs value := by
  unfold Hyper.Semiring.trueQs trueRowQs
  exact (List.mergeSort_perm
    ((value.foldl (init := []) fun acc row =>
      if row.v.w then acc ++ [row.v.nq.q] else acc)) (fun a b => a < b)).mem_iff

theorem trueQs_complete_of_coherent (value : List (KV (Cell Bool)))
    (hcoh : PinCellsCoherent value) :
    ∀ q, execTruth value (nqKey (pinNQ q)) = true →
      (Hyper.Semiring.trueQs value).contains q = true := by
  intro q ht
  unfold execTruth Lib.Hyper.weightAt at ht
  cases hlook : Lib.OrderedMap.lookupQ (nqKey (pinNQ q)) value with
  | none =>
      rw [hlook] at ht
      cases ht
  | some cell =>
      rw [hlook] at ht
      rcases BuildProof.lookupQ_some_key value (nqKey (pinNQ q)) cell hlook with
        ⟨row, hrow, hrowkey, hrowval⟩
      have hcelltrue : cell.w = true := ht
      subst hrowval
      rcases hcoh row hrow with ⟨hkco, hkind⟩
      have hkeyeq : nqKey row.v.nq = nqKey (pinNQ q) := by
        rw [← hkco, hrowkey]
      have hnqeq : row.v.nq = pinNQ q := pinNQ_eq_of_nqKey_eq_kind hkind hkeyeq
      have hqeq : row.v.nq.q = q := by
        rw [hnqeq]
        rfl
      have hmemrows : q ∈ trueRowQs value := by
        rw [mem_trueRowQs]
        exact ⟨row, hrow, hcelltrue, hqeq.symm⟩
      have hmemsorted : q ∈ Hyper.Semiring.trueQs value := by
        exact (mem_trueQs_iff q value).mpr hmemrows
      change List.elem q (Hyper.Semiring.trueQs value) = true
      rw [List.elem_eq_mem]
      simp [hmemsorted]


/-- Coherence of the output of the production bare roots run. -/
theorem pinCellsCoherent_bare_roots_output (pins : Array Hyper.Semiring.Pin)
    (miss : Std.HashSet String) (root : String) (fuel : Int) (p0 : Lib.Hyper.Pack Bool)
    (hfuel : ¬ fuel ≤ 0)
    (hresbare : Lib.Hyper.fixpoint Hyper.Semiring.sameB Hyper.Semiring.boolS true
      (Lib.Hyper.memOf (Lib.Hyper.build (Hyper.Semiring.hyperEdges pins miss)))
      [Hyper.Semiring.factB root] (Lib.Hyper.Start.roots [Hyper.Semiring.pq root]) fuel =
        Lib.Hyper.Ans.ok p0) :
    PinCellsCoherent p0.value := by
  let rowsBare := rowsOfPinsDrop pins miss
  have hshape : Hyper.Semiring.hyperEdges pins miss = pinRowsEdges rowsBare :=
    semiringHyperEdges_eq_pinRowsEdgesDrop pins miss
  have hresrun : Lib.Hyper.run sameBool boolSemiring true
      (Lib.Hyper.memOf (Lib.Hyper.build (pinRowsEdges rowsBare)))
      (pinBase root) (Lib.Hyper.Start.roots [pinNQ root]) fuel = Lib.Hyper.Ans.ok p0 := by
    have hres0 : Lib.Hyper.run sameBool boolSemiring true
        (Lib.Hyper.memOf (Lib.Hyper.build (Hyper.Semiring.hyperEdges pins miss)))
        (pinBase root) (Lib.Hyper.Start.roots [pinNQ root]) fuel = Lib.Hyper.Ans.ok p0 := by
      change Lib.Hyper.run sameBool boolSemiring true
        (Lib.Hyper.memOf (Lib.Hyper.build (Hyper.Semiring.hyperEdges pins miss)))
        (pinBase root) (Lib.Hyper.Start.roots [pinNQ root]) fuel = Lib.Hyper.Ans.ok p0
      exact hresbare
    rw [hshape] at hres0
    exact hres0
  exact pinCellsCoherent_run_roots_pin_output
    (Lib.Hyper.memOf (Lib.Hyper.build (pinRowsEdges rowsBare)))
    root fuel p0 (pin_build_seed_nil rowsBare)
    (pin_build_fetch_head_kind rowsBare) hfuel hresrun

/-- A successful run cannot have taken the initial nonpositive-fuel refusal. -/
theorem run_ok_positive_fuel {α : Type} (same : α → α → Bool)
    (s : Lib.Hyper.Semiring α) (stable : Bool) (m : Lib.Hyper.Mem α)
    (base : List (KV (Lib.Hyper.Cell α))) (start : Lib.Hyper.Start)
    (fuel : Int) (p : Lib.Hyper.Pack α)
    (hres : Lib.Hyper.run same s stable m base start fuel = Lib.Hyper.Ans.ok p) :
    ¬ fuel ≤ 0 := by
  intro hzero
  rw [Lib.Hyper.run.eq_def] at hres
  simp [hzero] at hres

/-- Production insert-only continuation for one root.  The production
`trueQs` bridge is discharged from `List.mergeSort` membership and the
coherence invariant of the cached bare-run output.  Positive fuel follows
from either successful executable run. -/
theorem run_delta_insert_only_production
    (pins : Array Hyper.Semiring.Pin) (miss : Std.HashSet String) (root : String)
    (fuel : Int) (p0 p : Lib.Hyper.Pack Bool)
    (hresbare : Lib.Hyper.fixpoint Hyper.Semiring.sameB Hyper.Semiring.boolS true
      (Lib.Hyper.memOf (Lib.Hyper.build (Hyper.Semiring.hyperEdges pins miss)))
      [Hyper.Semiring.factB root] (Lib.Hyper.Start.roots [Hyper.Semiring.pq root]) fuel =
        Lib.Hyper.Ans.ok p0)
    (hresdelta : Lib.Hyper.fixpoint sameB boolS true
      (Lib.Hyper.memOf (Lib.Hyper.build (hyperEdges pins)))
      p0.value (Lib.Hyper.Start.delta (productionDeltas pins miss (Hyper.Semiring.trueQs p0.value))) fuel =
        Lib.Hyper.Ans.ok p) :
    ∀ i, execTruth p.value ((pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) root).keyAt i) =
      Round2.Hypergraph.closure
        ((pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) root).liftGraph (hyperEdges pins))
        ((pinCensus ((pinRowPairs (rowsOfPins pins)).reverse) root).liftState
          (initialSt (pinBase root) (Lib.Hyper.Start.roots [pinNQ root]) fuel).value) i := by
  have hfuel : ¬ fuel ≤ 0 := by
    apply run_ok_positive_fuel Hyper.Semiring.sameB Hyper.Semiring.boolS true
      (Lib.Hyper.memOf (Lib.Hyper.build (Hyper.Semiring.hyperEdges pins miss)))
      [Hyper.Semiring.factB root] (Lib.Hyper.Start.roots [Hyper.Semiring.pq root]) fuel p0
    exact hresbare
  have hcoh : PinCellsCoherent p0.value :=
    pinCellsCoherent_bare_roots_output pins miss root fuel p0 hfuel hresbare
  have tqcomplete : ∀ q, execTruth p0.value (nqKey (pinNQ q)) = true →
      (Hyper.Semiring.trueQs p0.value).contains q = true :=
    trueQs_complete_of_coherent p0.value hcoh
  exact run_delta_insert_only_production_conditional pins miss root fuel p0 p hfuel hresbare
    tqcomplete hresdelta

end PinProof

end NfCompose.HyperRefinement
