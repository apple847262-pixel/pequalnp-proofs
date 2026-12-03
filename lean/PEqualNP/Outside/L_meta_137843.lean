import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_137843_aux

open PEqualNP.AndCount

private theorem sideTrue_congr {n k : ℕ} (U B : Finset (Fin n)) (F : Finset (Fin k)) (i : Fin k)
    (val val' : Fin k → Bool) (h : ∀ j : Fin k, j < i → val j = val' j) :
    AndCountCircuit.sideTrue U B F i val = AndCountCircuit.sideTrue U B F i val' := by
  unfold AndCountCircuit.sideTrue
  rw [decide_eq_decide]
  constructor
  · rintro (h1 | ⟨j, hj, hlt, hv⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨j, hj, hlt, by rw [← h j hlt]; exact hv⟩
  · rintro (h1 | ⟨j, hj, hlt, hv⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨j, hj, hlt, by rw [h j hlt]; exact hv⟩

private theorem fuel_indep {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) :
    ∀ (d d' : ℕ) (i : Fin C.size), i.val < d → i.val < d' →
      C.gateValFuel U d i = C.gateValFuel U d' i := by
  intro d
  induction d with
  | zero =>
    intro d' i h
    exact absurd h (Nat.not_lt_zero _)
  | succ e ih =>
    intro d' i h h'
    cases d' with
    | zero => exact absurd h' (Nat.not_lt_zero _)
    | succ e' =>
      have key : ∀ j : Fin C.size, j < i → C.gateValFuel U e j = C.gateValFuel U e' j := by
        intro j hj
        have hji : j.val < i.val := hj
        exact ih e' j (by omega) (by omega)
      show (AndCountCircuit.sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateValFuel U e) &&
          AndCountCircuit.sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateValFuel U e)) =
        (AndCountCircuit.sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateValFuel U e') &&
          AndCountCircuit.sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateValFuel U e'))
      rw [sideTrue_congr U (C.leftVars i) (C.leftGates i) i _ _ key,
        sideTrue_congr U (C.rightVars i) (C.rightGates i) i _ _ key]

private theorem gateVal_eq {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :
    C.gateVal U i =
      (AndCountCircuit.sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) &&
        AndCountCircuit.sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)) := by
  have hi : i.val < C.size := i.2
  obtain ⟨e, he⟩ : ∃ e, C.size = e + 1 := ⟨C.size - 1, by omega⟩
  have key : ∀ j : Fin C.size, j < i → C.gateValFuel U e j = C.gateVal U j := by
    intro j hj
    have hji : j.val < i.val := hj
    exact fuel_indep C U e C.size j (by omega) j.2
  have h1 : C.gateVal U i = C.gateValFuel U (e + 1) i :=
    fuel_indep C U C.size (e + 1) i i.2 (by omega)
  rw [h1]
  show (AndCountCircuit.sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateValFuel U e) &&
      AndCountCircuit.sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateValFuel U e)) = _
  rw [sideTrue_congr U (C.leftVars i) (C.leftGates i) i _ _ key,
    sideTrue_congr U (C.rightVars i) (C.rightGates i) i _ _ key]

private theorem side_split (C : AndCountCircuit 8) (U I J B : Finset (Fin 8))
    (F : Finset (Fin C.size)) (i : Fin C.size) (hU : U ⊆ I ∪ J)
    (ih : ∀ j < i, C.gateVal U j = true → C.gateVal I j = true ∨ C.gateVal J j = true) :
    AndCountCircuit.sideTrue U B F i (C.gateVal U) = true →
      AndCountCircuit.sideTrue I B F i (C.gateVal I) = true ∨
        AndCountCircuit.sideTrue J B F i (C.gateVal J) = true := by
  simp only [AndCountCircuit.sideTrue, decide_eq_true_eq]
  rintro (⟨v, hv, hu⟩ | ⟨j, hj, hji, ht⟩)
  · rcases Finset.mem_union.mp (hU hu) with h | h
    · exact Or.inl (Or.inl ⟨v, hv, h⟩)
    · exact Or.inr (Or.inl ⟨v, hv, h⟩)
  · rcases ih j hji ht with h | h
    · exact Or.inl (Or.inr ⟨j, hj, hji, h⟩)
    · exact Or.inr (Or.inr ⟨j, hj, hji, h⟩)

private theorem merge (C : AndCountCircuit 8) (I J U : Finset (Fin 8)) (hU : U ⊆ I ∪ J)
    (hs : ∀ i : Fin C.size,
      AndCountCircuit.sideTrue I (C.leftVars i) (C.leftGates i) i (C.gateVal I) =
        AndCountCircuit.sideTrue J (C.leftVars i) (C.leftGates i) i (C.gateVal J)) :
    C.eval U = true → C.eval I = true ∨ C.eval J = true := by
  have gate : ∀ i : Fin C.size, C.gateVal U i = true →
      C.gateVal I i = true ∨ C.gateVal J i = true := by
    intro i
    induction i using
      ((wellFounded_lt : WellFounded ((· < ·) : Fin C.size → Fin C.size → Prop)).induction) with
    | h i ih =>
      intro ht
      rw [gateVal_eq, Bool.and_eq_true] at ht
      rw [gateVal_eq C I, gateVal_eq C J]
      have hl := side_split C U I J _ _ i hU ih ht.1
      have hr := side_split C U I J _ _ i hU ih ht.2
      rw [hs i] at hl ⊢
      simp only [Bool.and_eq_true]
      tauto
  simp only [AndCountCircuit.eval, decide_eq_true_eq]
  rintro (⟨w, hw, h⟩ | ⟨i, hi, h⟩)
  · rcases Finset.mem_union.mp (hU h) with h | h
    · exact Or.inl (Or.inl ⟨w, hw, h⟩)
    · exact Or.inr (Or.inl ⟨w, hw, h⟩)
  · rcases gate i h with h | h
    · exact Or.inl (Or.inr ⟨i, hi, h⟩)
    · exact Or.inr (Or.inr ⟨i, hi, h⟩)

def rel : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
instance relDec : DecidableRel rel := by unfold rel; infer_instance

def rows : Fin 9 → Finset (Fin 8) := ![{0, 2}, {1, 3}, {2, 3}, {0, 1, 4}, {0, 1, 5}, {2, 6}, {4, 6}, {3, 7}, {5, 7}]

set_option maxRecDepth 8192 in
theorem rows_good : ∀ a : Fin 9,
    (∀ x ∈ rows a, ∀ y ∈ rows a, ¬ rel x y) ∧ (∀ u : Fin 8, u ∉ rows a → ∃ x ∈ rows a, rel u x) := by
  decide

theorem rows_differ : ∀ a b : Fin 9, a ≠ b → ∃ u ∈ rows a, u ∉ rows b := by
  decide

theorem impossible (C : AndCountCircuit 8) (small : C.size ≤ 3)
    (h : ∀ I : Finset (Fin 8), ((∀ x ∈ I, ∀ y ∈ I, ¬ rel x y) ∧ (∀ u : Fin 8, u ∉ I → ∃ x ∈ I, rel u x)) →
      C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) : False := by
  let code : Fin 9 → (Fin C.size → Bool) := fun a i =>
    AndCountCircuit.sideTrue (rows a) (C.leftVars i) (C.leftGates i) i (C.gateVal (rows a))
  have inj : Function.Injective code := by
    intro a b eq
    by_contra ne
    obtain ⟨u, ha, hb⟩ := rows_differ a b ne
    have fa := h _ (rows_good a)
    have fb := h _ (rows_good b)
    have r := merge C (rows a) (rows b) (insert u (rows b))
      (Finset.insert_subset (Finset.mem_union_left _ ha) Finset.subset_union_right)
      (fun i => congrFun eq i) (fb.2 u hb)
    simp [fa.1, fb.1] at r
  have count := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at count
  have : 2 ^ C.size ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) small
  omega

end PEqualNP.Outside.L_meta_137843_aux

theorem PEqualNP.Outside.L_meta_137843 : (¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true)) := by
  rintro ⟨C, _, small, sep⟩
  exact PEqualNP.Outside.L_meta_137843_aux.impossible C small sep
