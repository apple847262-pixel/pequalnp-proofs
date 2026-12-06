import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_859
open PEqualNP.CircuitLowerBounds

theorem s1_getD_app_lt {α : Type*} (l l2 : List α) (d : α) (i : ℕ) (h : i < l.length) :
    (l ++ l2).getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem s1_getD_app_right {α : Type*} (l l2 : List α) (d : α) (i : ℕ) (h : l.length ≤ i) :
    (l ++ l2).getD i d = l2.getD (i - l.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem s1_getD_ge {α : Type*} (l : List α) (d : α) (i : ℕ) (h : l.length ≤ i) :
    l.getD i d = d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

theorem s1_getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) (i : ℕ) :
    (List.ofFn f).getD i d = if h : i < n then f ⟨i, h⟩ else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> rfl

theorem s1_lt_of_getElem_some {α : Type*} {l : List α} {k : ℕ} {a : α} (h : l[k]? = some a) :
    k < l.length := by
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

def s1_cstep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem s1_foldl_len (gs : List Gate) (w : List Bool) :
    (gs.foldl s1_cstep w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [s1_cstep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem s1_foldl_stable (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl s1_cstep w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have hlen : i < (s1_cstep w g).length := by
      simp only [s1_cstep, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [List.foldl_cons, ih (s1_cstep w g) hlen]
    exact s1_getD_app_lt _ _ _ _ hi

theorem s1_wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl s1_cstep x := rfl

theorem s1_wires_len (C : Circuit) (x : List Bool) : (C.wires x).length = x.length + C.size := by
  rw [s1_wires_eq, s1_foldl_len]; rfl

theorem s1_wires_input (C : Circuit) (x : List Bool) (j : ℕ) (hj : j < x.length) :
    (C.wires x).getD j false = x.getD j false := by
  rw [s1_wires_eq]; exact s1_foldl_stable _ _ _ hj

theorem s1_wires_gate (C : Circuit) (x : List Bool) (k : ℕ) (g : Gate) (hg : C.gates[k]? = some g) :
    (C.wires x).getD (x.length + k) false =
      g.op.eval (g.inputs.map fun j => if j < x.length + k then (C.wires x).getD j false
        else false) := by
  obtain ⟨l1, l2, hl, hl1⟩ : ∃ l1 l2 : List Gate, C.gates = l1 ++ g :: l2 ∧ l1.length = k := by
    have hk : k < C.gates.length := s1_lt_of_getElem_some hg
    refine ⟨C.gates.take k, C.gates.drop (k + 1), ?_, by simp only [List.length_take]; omega⟩
    have h1 : C.gates[k] = g := by
      rw [List.getElem?_eq_getElem hk] at hg; exact Option.some.inj hg
    conv_lhs => rw [← List.take_append_drop k C.gates]
    rw [List.drop_eq_getElem_cons hk, h1]
  have hw : C.wires x = l2.foldl s1_cstep (s1_cstep (l1.foldl s1_cstep x) g) := by
    rw [s1_wires_eq, hl, List.foldl_append, List.foldl_cons]
  have hW : (l1.foldl s1_cstep x).length = x.length + k := by rw [s1_foldl_len, hl1]
  have key : ∀ j, j < x.length + k → (C.wires x).getD j false = (l1.foldl s1_cstep x).getD j false := by
    intro j hj
    rw [hw, s1_foldl_stable _ _ _ (by simp only [s1_cstep, List.length_append, List.length_singleton, hW]; omega)]
    exact s1_getD_app_lt _ _ _ _ (by omega)
  have hL : (C.wires x).getD (x.length + k) false =
      g.op.eval (g.inputs.map fun i => (l1.foldl s1_cstep x).getD i false) := by
    rw [hw, s1_foldl_stable _ _ _ (by simp only [s1_cstep, List.length_append, List.length_singleton, hW]; omega)]
    simp only [s1_cstep]
    rw [s1_getD_app_right _ _ _ _ (by omega), hW, Nat.sub_self, List.getD_cons_zero]
  rw [hL]
  congr 1
  apply List.map_congr_left
  intro j _
  split_ifs with h
  · exact (key j h).symm
  · exact s1_getD_ge _ _ _ (by omega)

def gstep {α : Type} (E : Gate → List α → α) (d : α) (w : List α) (g : Gate) : List α :=
  w ++ [E g (g.inputs.map fun i => w.getD i d)]

theorem gfold_len {α : Type} (E : Gate → List α → α) (d : α) (gs : List Gate) (w : List α) :
    (gs.foldl (gstep E d) w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [gstep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem gfold_stable {α : Type} (E : Gate → List α → α) (d : α) (gs : List Gate) (w : List α)
    (i : ℕ) (hi : i < w.length) :
    (gs.foldl (gstep E d) w).getD i d = w.getD i d := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have hlen : i < (gstep E d w g).length := by
      simp only [gstep, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [List.foldl_cons, ih (gstep E d w g) hlen]
    exact s1_getD_app_lt _ _ _ _ hi

theorem gfold_gate {α : Type} (E : Gate → List α → α) (d : α) (gs : List Gate) (x : List α)
    (k : ℕ) (g : Gate) (hg : gs[k]? = some g) :
    (gs.foldl (gstep E d) x).getD (x.length + k) d =
      E g (g.inputs.map fun j => if j < x.length + k then (gs.foldl (gstep E d) x).getD j d
        else d) := by
  obtain ⟨l1, l2, hl, hl1⟩ : ∃ l1 l2 : List Gate, gs = l1 ++ g :: l2 ∧ l1.length = k := by
    have hk : k < gs.length := s1_lt_of_getElem_some hg
    refine ⟨gs.take k, gs.drop (k + 1), ?_, by simp only [List.length_take]; omega⟩
    have h1 : gs[k] = g := by
      rw [List.getElem?_eq_getElem hk] at hg; exact Option.some.inj hg
    conv_lhs => rw [← List.take_append_drop k gs]
    rw [List.drop_eq_getElem_cons hk, h1]
  have hw : gs.foldl (gstep E d) x =
      l2.foldl (gstep E d) (gstep E d (l1.foldl (gstep E d) x) g) := by
    rw [hl, List.foldl_append, List.foldl_cons]
  have hW : (l1.foldl (gstep E d) x).length = x.length + k := by rw [gfold_len, hl1]
  have hS : x.length + k < (gstep E d (l1.foldl (gstep E d) x) g).length := by
    simp only [gstep, List.length_append, List.length_singleton, hW]; omega
  have key : ∀ j, j < x.length + k →
      (gs.foldl (gstep E d) x).getD j d = (l1.foldl (gstep E d) x).getD j d := by
    intro j hj
    rw [hw, gfold_stable _ _ _ _ _ (by omega)]
    exact s1_getD_app_lt _ _ _ _ (by omega)
  have hL : (gs.foldl (gstep E d) x).getD (x.length + k) d =
      E g (g.inputs.map fun i => (l1.foldl (gstep E d) x).getD i d) := by
    rw [hw, gfold_stable _ _ _ _ _ hS]
    simp only [gstep]
    rw [s1_getD_app_right _ _ _ _ (by omega), hW, Nat.sub_self, List.getD_cons_zero]
  rw [hL]
  congr 1
  apply List.map_congr_left
  intro j _
  split_ifs with h
  · exact (key j h).symm
  · exact s1_getD_ge _ _ _ (by omega)

theorem depths_eq (C : Circuit) (N : ℕ) :
    C.depths N = C.gates.foldl (gstep (fun _ l => l.foldr max 0 + 1) 0) (List.replicate N 0) :=
  rfl

theorem dep_gate (C : Circuit) (N k : ℕ) (g : Gate) (hg : C.gates[k]? = some g) :
    (C.depths N).getD (N + k) 0 =
      (g.inputs.map fun j => if j < N + k then (C.depths N).getD j 0 else 0).foldr max 0 + 1 := by
  have h := gfold_gate (fun _ l => l.foldr max 0 + 1) 0 C.gates (List.replicate N 0) k g hg
  rw [List.length_replicate] at h
  rw [depths_eq]
  exact h

theorem le_foldr_max (l : List ℕ) (a : ℕ) (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h'
    · exact le_max_left _ _
    · exact le_trans (ih h') (le_max_right _ _)

theorem dep_in (C : Circuit) (N k : ℕ) (g : Gate) (hg : C.gates[k]? = some g) (p : ℕ)
    (hp : p ∈ g.inputs) :
    (if p < N + k then (C.depths N).getD p 0 else 0) + 1 ≤ (C.depths N).getD (N + k) 0 := by
  rw [dep_gate C N k g hg]
  have hm : (if p < N + k then (C.depths N).getD p 0 else 0) ∈
      g.inputs.map (fun j => if j < N + k then (C.depths N).getD j 0 else 0) :=
    List.mem_map.2 ⟨p, hp, rfl⟩
  have := le_foldr_max _ _ hm
  omega

theorem dep_pos (C : Circuit) (N k : ℕ) (g : Gate) (hg : C.gates[k]? = some g) :
    1 ≤ (C.depths N).getD (N + k) 0 := by
  rw [dep_gate C N k g hg]
  omega

def T (j : ℕ) : ℕ := j * (j - 1) / 2
def pe (i j : ℕ) : ℕ := j * (j - 1) / 2 + i

theorem T_succ (j : ℕ) : T (j + 1) = T j + j := by
  unfold T
  rcases j with _ | j
  · simp
  · have h : (j + 1 + 1) * (j + 1 + 1 - 1) = (j + 1) * (j + 1 - 1) + 2 * (j + 1) := by
      simp only [Nat.add_sub_cancel]; ring
    rw [h, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

theorem T_mono {a b : ℕ} (h : a ≤ b) : T a ≤ T b :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

theorem pe_eq (i j : ℕ) : pe i j = T j + i := rfl

theorem pe_lt {i j n : ℕ} (hij : i < j) (hj : j < n) : pe i j < T n := by
  have h1 := T_succ j
  have h2 := T_mono (show j + 1 ≤ n by omega)
  rw [pe_eq]; omega

theorem pe_inj {i j i' j' : ℕ} (h : i < j) (h' : i' < j') (he : pe i j = pe i' j') :
    i = i' ∧ j = j' := by
  rcases lt_trichotomy j j' with hl | rfl | hl
  · have := pe_lt h hl
    rw [he, pe_eq] at this; omega
  · rw [pe_eq, pe_eq] at he; omega
  · have := pe_lt h' hl
    rw [← he, pe_eq] at this; omega

theorem T_three {n : ℕ} (hn : 3 ≤ n) : 3 ≤ T n := by
  have := T_mono hn
  have h3 : T 3 = 3 := by decide
  omega

theorem pe_last {n : ℕ} (hn : 2 ≤ n) : pe (n - 2) (n - 1) = T n - 1 := by
  have := T_succ (n - 1)
  rw [show n - 1 + 1 = n by omega] at this
  rw [pe_eq]; omega

theorem pe_lt_last {i j n : ℕ} (hij : i < j) (hj : j < n) (hne : ¬(i = n - 2 ∧ j = n - 1)) :
    pe i j < T n - 1 := by
  have h1 := pe_lt hij hj
  have h2 := pe_last (show 2 ≤ n by omega)
  rcases Nat.lt_or_ge (pe i j) (T n - 1) with h | h
  · exact h
  · exfalso
    have he : pe i j = pe (n - 2) (n - 1) := by omega
    have := pe_inj hij (by omega) he
    exact hne this

def pairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap (fun j => (List.range j).map (fun i => (i, j)))

theorem pairs_succ (n : ℕ) : pairs (n + 1) = pairs n ++ (List.range n).map (fun i => (i, n)) := by
  simp [pairs, List.range_succ, List.flatMap_append]

theorem pairs_len (n : ℕ) : (pairs n).length = T n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairs_succ, List.length_append, ih, List.length_map, List.length_range, T_succ]

theorem pairs_get {i j n : ℕ} (hij : i < j) (hj : j < n) : (pairs n)[pe i j]? = some (i, j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pairs_succ]
    rcases Nat.lt_or_ge j n with h | h
    · rw [List.getElem?_append_left (by rw [pairs_len]; exact pe_lt hij h)]
      exact ih h
    · have hjn : j = n := by omega
      subst hjn
      rw [List.getElem?_append_right (by rw [pairs_len, pe_eq]; omega), pairs_len, pe_eq,
        Nat.add_sub_cancel_left]
      simp [hij]

theorem pairs_mem (i j n : ℕ) : (i, j) ∈ pairs n ↔ i < j ∧ j < n := by
  simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨b, hb, a, ha, rfl, rfl⟩; exact ⟨ha, hb⟩
  · rintro ⟨h1, h2⟩; exact ⟨j, h2, i, h1, rfl, rfl⟩

theorem pairs_get_mem {n k : ℕ} (hk : k < T n) :
    ∃ i j, i < j ∧ j < n ∧ (pairs n)[k]? = some (i, j) := by
  have hk' : k < (pairs n).length := by rw [pairs_len]; exact hk
  have hm := List.getElem_mem hk'
  have hq : (pairs n)[k]? = some (pairs n)[k] := List.getElem?_eq_getElem hk'
  generalize (pairs n)[k] = q at hm hq
  obtain ⟨i, j⟩ := q
  exact ⟨i, j, ((pairs_mem i j n).1 hm).1, ((pairs_mem i j n).1 hm).2, hq⟩

theorem count_idx (x : List Bool) :
    x.count true = ((Finset.range x.length).filter (fun k => x.getD k false = true)).card := by
  induction x using List.reverseRecOn with
  | nil => simp
  | append_singleton l b ih =>
    rw [List.count_append, ih, List.length_append, List.length_singleton, Finset.range_add_one,
      Finset.filter_insert]
    have h1 : ∀ k ∈ Finset.range l.length,
        ((l ++ [b]).getD k false = true ↔ l.getD k false = true) := by
      intro k hk; rw [s1_getD_app_lt _ _ _ _ (Finset.mem_range.1 hk)]
    rw [Finset.filter_congr h1]
    have h2 : (l ++ [b]).getD l.length false = b := by
      rw [s1_getD_app_right _ _ _ _ le_rfl]; simp
    rw [h2]
    cases b
    · simp
    · simp only [↓reduceIte]; rw [Finset.card_insert_of_notMem (by simp)]; simp

theorem only_three (x : List Bool) (h3 : x.count true = 3) (i1 i2 i3 k : ℕ)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3)
    (t1 : x.getD i1 false = true) (t2 : x.getD i2 false = true) (t3 : x.getD i3 false = true)
    (hk1 : k ≠ i1) (hk2 : k ≠ i2) (hk3 : k ≠ i3) : x.getD k false = false := by
  by_contra hc
  have hk : x.getD k false = true := by simpa using hc
  have lt : ∀ j, x.getD j false = true → j < x.length := by
    intro j hj
    by_contra hge
    rw [s1_getD_ge _ _ _ (by omega)] at hj; cases hj
  have hsub : ({i1, i2, i3, k} : Finset ℕ) ⊆
      (Finset.range x.length).filter (fun k => x.getD k false = true) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    rcases hj with rfl | rfl | rfl | rfl
    · exact ⟨lt _ t1, t1⟩
    · exact ⟨lt _ t2, t2⟩
    · exact ⟨lt _ t3, t3⟩
    · exact ⟨lt _ hk, hk⟩
  have hc4 := Finset.card_le_card hsub
  rw [← count_idx, h3] at hc4
  have : ({i1, i2, i3, k} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_pair (by omega)]
  omega

def pid (u v : ℕ) : ℕ := if u < v then pe u v else pe v u

theorem pid_comm (u v : ℕ) (h : u ≠ v) : pid u v = pid v u := by
  unfold pid
  rcases Nat.lt_or_gt_of_ne h with h' | h'
  · have : ¬ v < u := by omega
    simp [h', this]
  · have : ¬ u < v := by omega
    simp [h', this]

theorem pid_lt {u v n : ℕ} (h : u ≠ v) (hu : u < n) (hv : v < n) : pid u v < T n := by
  unfold pid
  split_ifs with h'
  · exact pe_lt h' hv
  · exact pe_lt (by omega) hu

theorem pid_inj {u v u' v' : ℕ} (h : u ≠ v) (h' : u' ≠ v') (he : pid u v = pid u' v') :
    (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  unfold pid at he
  split_ifs at he with h1 h2 h2
  · have := pe_inj h1 h2 he; omega
  · have := pe_inj h1 (by omega) he; omega
  · have := pe_inj (by omega) h2 he; omega
  · have := pe_inj (by omega) (by omega) he; omega

def Kw (E x y : ℕ) : ℕ := if y < x then 2 * E + pe y x else 3 * E + pe x y

def kg (n x y : ℕ) : Gate :=
  ⟨GateOp.or, (T n + pid x y) :: ((List.range n).filter (fun b => b ≠ x ∧ b ≠ y)).map
    (fun b => pid b y)⟩

def gg (n a b : ℕ) : Gate :=
  ⟨GateOp.and, pe a b ::
    ((((pairs n).filter (fun q => q.1 ≠ a ∧ q.1 ≠ b ∧ q.2 ≠ a ∧ q.2 ≠ b)).map
      (fun q => T n + pe q.1 q.2)) ++
    (Kw (T n) b a :: ((List.range n).filter (fun c => c ≠ a ∧ c ≠ b)).map
      (fun c => Kw (T n) a c)))⟩

def outg (n : ℕ) : Gate := ⟨GateOp.or, (List.range (T n)).map (fun q => 4 * T n - 1 + q)⟩

def KD (n : ℕ) : List Gate := (pairs n).map (fun q => kg n q.2 q.1)
def KU (n : ℕ) : List Gate := ((pairs n).map (fun q => kg n q.1 q.2)).take (T n - 1)
def GG (n : ℕ) : List Gate := (pairs n).map (fun q => gg n q.1 q.2)

def circ (n : ℕ) : Circuit := ⟨KD n ++ KU n ++ GG n ++ [outg n], 5 * T n - 1⟩

theorem KD_len (n : ℕ) : (KD n).length = T n := by simp [KD, pairs_len]
theorem KU_len (n : ℕ) : (KU n).length = T n - 1 := by
  simp [KU, pairs_len]
theorem GG_len (n : ℕ) : (GG n).length = T n := by simp [GG, pairs_len]

theorem circ_size (n : ℕ) (hn : 1 ≤ T n) : (circ n).size = 3 * T n := by
  simp only [circ, Circuit.size, List.length_append, KD_len, KU_len, GG_len,
    List.length_singleton]
  omega

theorem gate_KD {n i j : ℕ} (hij : i < j) (hj : j < n) :
    (circ n).gates[pe i j]? = some (kg n j i) := by
  have hl := pe_lt hij hj
  simp only [circ]
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_left (by rw [KD_len]; exact hl)]
  simp [KD, pairs_get hij hj]

theorem gate_KU {n i j : ℕ} (hij : i < j) (hj : j < n) (hl : pe i j < T n - 1) :
    (circ n).gates[T n + pe i j]? = some (kg n i j) := by
  simp only [circ]
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by rw [KD_len]; omega),
    KD_len, Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [KU_len]; exact hl)]
  simp only [KU]
  rw [List.getElem?_take_of_lt hl]
  simp [pairs_get hij hj]

theorem gate_GG {n k : ℕ} (hn : 1 ≤ T n) (hk : k < T n) :
    (circ n).gates[2 * T n - 1 + k]? = (GG n)[k]? := by
  simp only [circ]
  rw [List.append_assoc, List.getElem?_append_right (by rw [List.length_append, KD_len, KU_len]; omega),
    List.length_append, KD_len, KU_len, List.getElem?_append_left (by rw [GG_len]; omega)]
  congr 1; omega

theorem gate_GG' {n k : ℕ} (hn : 1 ≤ T n) (hk : k < T n) :
    ∃ a b, a < b ∧ b < n ∧ (circ n).gates[2 * T n - 1 + k]? = some (gg n a b) := by
  obtain ⟨a, b, hab, hb, hq⟩ := pairs_get_mem hk
  refine ⟨a, b, hab, hb, ?_⟩
  rw [gate_GG hn hk]
  simp [GG, hq]

theorem gate_out {n : ℕ} (hn : 1 ≤ T n) : (circ n).gates[3 * T n - 1]? = some (outg n) := by
  simp only [circ]
  rw [List.getElem?_append_right (by simp only [List.length_append, KD_len, KU_len, GG_len]; omega)]
  simp only [List.length_append, KD_len, KU_len, GG_len]
  rw [show 3 * T n - 1 - (T n + (T n - 1) + T n) = 0 by omega]
  rfl

theorem gate_K {n k : ℕ} (hn : 1 ≤ T n) (hk : k < 2 * T n - 1) :
    ∃ x y, x ≠ y ∧ x < n ∧ y < n ∧ (circ n).gates[k]? = some (kg n x y) := by
  rcases Nat.lt_or_ge k (T n) with h | h
  · obtain ⟨i, j, hij, hj, hq⟩ := pairs_get_mem h
    refine ⟨j, i, by omega, hj, by omega, ?_⟩
    simp only [circ]
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_left (by rw [KD_len]; exact h)]
    simp [KD, hq]
  · obtain ⟨i, j, hij, hj, hq⟩ := pairs_get_mem (show k - T n < T n by omega)
    refine ⟨i, j, by omega, by omega, hj, ?_⟩
    simp only [circ]
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by rw [KD_len]; omega),
      KD_len, List.getElem?_append_left (by rw [KU_len]; omega)]
    simp only [KU]
    rw [List.getElem?_take_of_lt (by omega)]
    simp [hq]

theorem circ_ops (n : ℕ) : ∀ g ∈ (circ n).gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  simp only [circ, List.mem_append, List.mem_singleton] at hg
  rcases hg with ((h | h) | h) | rfl
  · simp only [KD, List.mem_map] at h; obtain ⟨q, _, rfl⟩ := h; right; rfl
  · simp only [KU] at h
    have := List.mem_of_mem_take h
    simp only [List.mem_map] at this; obtain ⟨q, _, rfl⟩ := this; right; rfl
  · simp only [GG, List.mem_map] at h; obtain ⟨q, _, rfl⟩ := h; left; rfl
  · right; rfl

def XX (x : List Bool) : List Bool := x ++ x.map (fun b => !b)

theorem XX_len (x : List Bool) : (XX x).length = 2 * x.length := by
  simp only [XX, List.length_append, List.length_map]; omega

theorem W_bit {x : List Bool} {E k : ℕ} (C : Circuit) (hx : x.length = E) (hk : k < E) :
    (C.wires (XX x)).getD k false = x.getD k false := by
  rw [s1_wires_input _ _ _ (by rw [XX_len]; omega), XX, s1_getD_app_lt _ _ _ _ (by omega)]

theorem W_neg {x : List Bool} {E k : ℕ} (C : Circuit) (hx : x.length = E) (hk : k < E) :
    (C.wires (XX x)).getD (E + k) false = !x.getD k false := by
  rw [s1_wires_input _ _ _ (by rw [XX_len]; omega), XX, s1_getD_app_right _ _ _ _ (by omega),
    show E + k - x.length = k by omega]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (show k < x.length by omega)]
  rfl

theorem W_gate {x : List Bool} {E : ℕ} (C : Circuit) (hx : x.length = E) (k : ℕ) (g : Gate)
    (hg : C.gates[k]? = some g) :
    (C.wires (XX x)).getD (2 * E + k) false =
      g.op.eval (g.inputs.map fun j => if j < 2 * E + k then (C.wires (XX x)).getD j false
        else false) := by
  have := s1_wires_gate C (XX x) k g hg
  rw [XX_len, hx] at this; exact this

theorem or_eval (l : List ℕ) (f : ℕ → Bool) :
    GateOp.or.eval (l.map f) = true ↔ ∃ j ∈ l, f j = true := by
  simp [GateOp.eval, List.any_map]

theorem and_eval (l : List ℕ) (f : ℕ → Bool) :
    GateOp.and.eval (l.map f) = true ↔ ∀ j ∈ l, f j = true := by
  simp [GateOp.eval, List.all_map]

theorem guard_iff (c : Prop) [Decidable c] (b : Bool) :
    (if c then b else false) = true ↔ c ∧ b = true := by
  split_ifs <;> simp [*]

theorem K_sem {n : ℕ} {x : List Bool} (hx : x.length = T n) {k a c : ℕ} (hac : a ≠ c)
    (ha : a < n) (hc : c < n) (hg : (circ n).gates[k]? = some (kg n a c)) :
    ((circ n).wires (XX x)).getD (2 * T n + k) false = true ↔
      (x.getD (pid a c) false = false ∨
        ∃ b, b < n ∧ b ≠ a ∧ b ≠ c ∧ x.getD (pid b c) false = true) := by
  rw [W_gate _ hx k _ hg]
  simp only [kg]
  rw [or_eval]
  have hl := pid_lt hac ha hc
  constructor
  · rintro ⟨j, hj, hv⟩
    rw [guard_iff] at hv
    rcases List.mem_cons.1 hj with rfl | hj
    · left
      have := hv.2
      rw [W_neg _ hx hl] at this
      simpa using this
    · right
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hj
      rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hb
      refine ⟨b, hb.1, hb.2.1, hb.2.2, ?_⟩
      have := hv.2
      rwa [W_bit _ hx (pid_lt hb.2.2 hb.1 hc)] at this
  · rintro (h1 | ⟨b, hb, hba, hbc, h1⟩)
    · refine ⟨T n + pid a c, List.mem_cons_self .., ?_⟩
      rw [guard_iff]
      refine ⟨by omega, ?_⟩
      rw [W_neg _ hx hl, h1]; rfl
    · have hl2 := pid_lt hbc hb hc
      refine ⟨pid b c, List.mem_cons_of_mem _ (List.mem_map.2 ⟨b, ?_, rfl⟩), ?_⟩
      · rw [List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨hb, hba, hbc⟩
      · rw [guard_iff]
        exact ⟨by omega, by rw [W_bit _ hx hl2]; exact h1⟩

theorem Kw_at {n a c : ℕ} (hn : 3 ≤ n) (hac : a ≠ c) (ha : a < n) (hc : c < n)
    (hl : ¬(a = n - 2 ∧ c = n - 1)) :
    2 * T n ≤ Kw (T n) a c ∧ Kw (T n) a c < 4 * T n - 1 ∧
      (circ n).gates[Kw (T n) a c - 2 * T n]? = some (kg n a c) := by
  have hE := T_three hn
  unfold Kw
  split_ifs with h
  · have := pe_lt h ha
    refine ⟨by omega, by omega, ?_⟩
    rw [show 2 * T n + pe c a - 2 * T n = pe c a by omega]
    exact gate_KD h ha
  · have h' : a < c := by omega
    have := pe_lt_last h' hc hl
    refine ⟨by omega, by omega, ?_⟩
    rw [show 3 * T n + pe a c - 2 * T n = T n + pe a c by omega]
    exact gate_KU h' hc this

theorem Kw_sem {n : ℕ} {x : List Bool} (hn : 3 ≤ n) (hx : x.length = T n) {a c : ℕ}
    (hac : a ≠ c) (ha : a < n) (hc : c < n) (hl : ¬(a = n - 2 ∧ c = n - 1)) :
    ((circ n).wires (XX x)).getD (Kw (T n) a c) false = true ↔
      (x.getD (pid a c) false = false ∨
        ∃ b, b < n ∧ b ≠ a ∧ b ≠ c ∧ x.getD (pid b c) false = true) := by
  obtain ⟨h1, _, h3⟩ := Kw_at hn hac ha hc hl
  rw [← K_sem hx hac ha hc h3, Nat.add_sub_cancel' h1]

theorem pid_lt' {u v : ℕ} (h : u < v) : pid u v = pe u v := by simp [pid, h]

theorem gg_mem_bit (n a b : ℕ) : pe a b ∈ (gg n a b).inputs := List.mem_cons_self ..

theorem gg_mem_neg {n a b u v : ℕ} (huv : u < v) (hv : v < n) (hu1 : u ≠ a) (hu2 : u ≠ b)
    (hv1 : v ≠ a) (hv2 : v ≠ b) : T n + pe u v ∈ (gg n a b).inputs := by
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  apply List.mem_map.2
  refine ⟨(u, v), ?_, rfl⟩
  rw [List.mem_filter, pairs_mem, decide_eq_true_eq]
  exact ⟨⟨huv, hv⟩, hu1, hu2, hv1, hv2⟩

theorem gg_mem_Kba (n a b : ℕ) : Kw (T n) b a ∈ (gg n a b).inputs :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..))

theorem gg_mem_Kac {n a b c : ℕ} (hc : c < n) (h1 : c ≠ a) (h2 : c ≠ b) :
    Kw (T n) a c ∈ (gg n a b).inputs := by
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  apply List.mem_cons_of_mem
  apply List.mem_map.2
  refine ⟨c, ?_, rfl⟩
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨hc, h1, h2⟩

theorem gg_inputs {n a b j : ℕ} (hn : 3 ≤ n) (hab : a < b) (hb : b < n)
    (hj : j ∈ (gg n a b).inputs) : j < 2 * T n ∨ (2 * T n ≤ j ∧ j < 4 * T n - 1) := by
  simp only [gg, List.mem_cons, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at hj
  rcases hj with rfl | (⟨⟨u, v⟩, ⟨huv, -⟩, rfl⟩ | rfl | ⟨c, ⟨hc, hca, hcb⟩, rfl⟩)
  · left; have := pe_lt hab hb; omega
  · left; rw [pairs_mem] at huv; have := pe_lt huv.1 huv.2; simp only; omega
  · right; have := Kw_at hn (show b ≠ a by omega) hb (by omega) (by omega); omega
  · right; have := Kw_at hn (show a ≠ c by omega) (by omega) hc (by omega); omega

theorem eval_out {n : ℕ} {x : List Bool} (hn : 3 ≤ n) (hx : x.length = T n) :
    (circ n).eval (XX x) = true ↔ ∃ q, q < T n ∧
      ((circ n).wires (XX x)).getD (2 * T n + (2 * T n - 1 + q)) false = true := by
  have hE := T_three hn
  unfold Circuit.eval
  rw [show (circ n).output = 2 * T n + (3 * T n - 1) by simp only [circ]; omega,
    W_gate _ hx _ _ (gate_out (by omega))]
  simp only [outg]
  rw [or_eval]
  constructor
  · rintro ⟨j, hj, hv⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
    rw [List.mem_range] at hq
    rw [guard_iff] at hv
    exact ⟨q, hq, by rw [show 2 * T n + (2 * T n - 1 + q) = 4 * T n - 1 + q by omega]; exact hv.2⟩
  · rintro ⟨q, hq, hv⟩
    refine ⟨4 * T n - 1 + q, List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩, ?_⟩
    rw [guard_iff]
    exact ⟨by omega, by rw [show 4 * T n - 1 + q = 2 * T n + (2 * T n - 1 + q) by omega]; exact hv⟩

theorem G_sem {n : ℕ} {x : List Bool} (hn : 3 ≤ n) (hx : x.length = T n) {q a b : ℕ}
    (hab : a < b) (hb : b < n) (hg : (circ n).gates[2 * T n - 1 + q]? = some (gg n a b)) :
    ((circ n).wires (XX x)).getD (2 * T n + (2 * T n - 1 + q)) false = true ↔
      ∀ j ∈ (gg n a b).inputs, ((circ n).wires (XX x)).getD j false = true := by
  rw [W_gate _ hx _ _ hg]
  have hgg : (gg n a b).op = GateOp.and := rfl
  rw [hgg, and_eval]
  constructor
  · intro h j hj; exact ((guard_iff _ _).1 (h j hj)).2
  · intro h j hj
    rw [guard_iff]
    refine ⟨?_, h j hj⟩
    have := gg_inputs hn hab hb hj; have := T_three hn; omega

theorem sound {n : ℕ} (hn : 3 ≤ n) {x : List Bool} (hx : x.length = T n)
    (h : (circ n).eval (XX x) = true) :
    ∃ a b c, a < n ∧ b < n ∧ c < n ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      x.getD (pid a b) false = true ∧ x.getD (pid a c) false = true ∧
      x.getD (pid b c) false = true := by
  have hE := T_three hn
  obtain ⟨q, hq, hv⟩ := (eval_out hn hx).1 h
  obtain ⟨a, b, hab, hb, hg⟩ := gate_GG' (by omega) hq
  have hall := (G_sem hn hx hab hb hg).1 hv
  have eab : x.getD (pid a b) false = true := by
    have := hall _ (gg_mem_bit n a b)
    rwa [W_bit _ hx (pe_lt hab hb), ← pid_lt' hab] at this
  have hK1 := (Kw_sem hn hx (show b ≠ a by omega) hb (by omega) (by omega)).1
    (hall _ (gg_mem_Kba n a b))
  rcases hK1 with h1 | ⟨c, hc, hcb, hca, eca⟩
  · rw [pid_comm b a (by omega), eab] at h1; cases h1
  have hK2 := (Kw_sem hn hx (show a ≠ c by omega) (by omega) hc (by omega)).1
    (hall _ (gg_mem_Kac hc hca hcb))
  rcases hK2 with h2 | ⟨b', hb', hb'a, hb'c, eb'c⟩
  · rw [pid_comm a c (by omega), eca] at h2; cases h2
  by_cases hbb : b' = b
  · subst hbb
    refine ⟨a, b', c, by omega, hb, hc, by omega, by omega, by omega, eab, ?_, eb'c⟩
    rw [pid_comm a c (by omega)]; exact eca
  · exfalso
    have hneg : ∀ u v, u < v → v < n → u ≠ a → u ≠ b → v ≠ a → v ≠ b →
        x.getD (pe u v) false = false := by
      intro u v huv hv h1 h2 h3 h4
      have := hall _ (gg_mem_neg huv hv h1 h2 h3 h4)
      rw [W_neg _ hx (pe_lt huv hv)] at this
      simpa using this
    have : x.getD (pid b' c) false = false := by
      unfold pid
      split_ifs with hh
      · exact hneg _ _ hh hc hb'a hbb (by omega) hcb
      · exact hneg _ _ (by omega) hb' (by omega) hcb hb'a hbb
    rw [this] at eb'c; cases eb'c

theorem pid_ne {u v u' v' : ℕ} (h : u ≠ v) (h' : u' ≠ v')
    (hn : ¬((u = u' ∧ v = v') ∨ (u = v' ∧ v = u'))) : pid u v ≠ pid u' v' :=
  fun he => hn (pid_inj h h' he)

theorem complete {n : ℕ} (hn : 3 ≤ n) {x : List Bool} (hx : x.length = T n)
    (h3 : x.count true = 3) {a b c : ℕ} (hab : a < b) (hb : b < n) (hc : c < n)
    (hca : c ≠ a) (hcb : c ≠ b) (eab : x.getD (pid a b) false = true)
    (eac : x.getD (pid a c) false = true) (ebc : x.getD (pid b c) false = true) :
    (circ n).eval (XX x) = true := by
  have hE := T_three hn
  have off : ∀ u v, u ≠ v → ¬((u = a ∧ v = b) ∨ (u = b ∧ v = a)) →
      ¬((u = a ∧ v = c) ∨ (u = c ∧ v = a)) → ¬((u = b ∧ v = c) ∨ (u = c ∧ v = b)) →
      x.getD (pid u v) false = false := by
    intro u v huv n1 n2 n3
    have q1 : a ≠ b := by omega
    have q2 : a ≠ c := by omega
    have q3 : b ≠ c := by omega
    have r1 : ¬((a = a ∧ b = c) ∨ (a = c ∧ b = a)) := by omega
    have r2 : ¬((a = b ∧ b = c) ∨ (a = c ∧ b = b)) := by omega
    have r3 : ¬((a = b ∧ c = c) ∨ (a = c ∧ c = b)) := by omega
    have d1 : pid a b ≠ pid a c := pid_ne q1 q2 r1
    have d2 : pid a b ≠ pid b c := pid_ne q1 q3 r2
    have d3 : pid a c ≠ pid b c := pid_ne q2 q3 r3
    have k1 : pid u v ≠ pid a b := pid_ne huv q1 n1
    have k2 : pid u v ≠ pid a c := pid_ne huv q2 n2
    have k3 : pid u v ≠ pid b c := pid_ne huv q3 n3
    exact only_three x h3 _ _ _ _ d1 d2 d3 eab eac ebc k1 k2 k3
  rw [eval_out hn hx]
  refine ⟨pe a b, pe_lt hab hb, ?_⟩
  have hg : (circ n).gates[2 * T n - 1 + pe a b]? = some (gg n a b) := by
    rw [gate_GG (by omega) (pe_lt hab hb)]; simp [GG, pairs_get hab hb]
  rw [G_sem hn hx hab hb hg]
  intro j hj
  simp only [gg, List.mem_cons, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at hj
  rcases hj with rfl | (⟨⟨u, v⟩, ⟨huv, hu1, hu2, hv1, hv2⟩, rfl⟩ | rfl | ⟨c', ⟨hc', hc'a, hc'b⟩, rfl⟩)
  · rw [W_bit _ hx (pe_lt hab hb), ← pid_lt' hab]; exact eab
  · rw [pairs_mem] at huv
    simp only at hu1 hu2 hv1 hv2 ⊢
    rw [W_neg _ hx (pe_lt huv.1 huv.2), ← pid_lt' huv.1,
      off u v (by omega) (by omega) (by omega) (by omega)]
    rfl
  · rw [Kw_sem hn hx (show b ≠ a by omega) hb (by omega) (by omega)]
    right; exact ⟨c, hc, hcb, hca, by rw [pid_comm c a hca]; exact eac⟩
  · rw [Kw_sem hn hx (show a ≠ c' by omega) (by omega) hc' (by omega)]
    by_cases hcc : c' = c
    · subst hcc; right; exact ⟨b, hb, by omega, by omega, ebc⟩
    · left; exact off a c' (by omega) (by omega) (by omega) (by omega)

theorem foldr_max_le (l : List ℕ) (d : ℕ) (h : ∀ a ∈ l, a ≤ d) : l.foldr max 0 ≤ d := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.foldr_cons]
    exact max_le (h b (List.mem_cons_self ..)) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem dep_le (C : Circuit) (N k : ℕ) (g : Gate) (hg : C.gates[k]? = some g) (d : ℕ)
    (h : ∀ j ∈ g.inputs, j < N + k → (C.depths N).getD j 0 ≤ d) :
    (C.depths N).getD (N + k) 0 ≤ d + 1 := by
  rw [dep_gate C N k g hg]
  have : (g.inputs.map fun j => if j < N + k then (C.depths N).getD j 0 else 0).foldr max 0
      ≤ d := by
    apply foldr_max_le
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    split_ifs with hh
    · exact h j hj hh
    · exact Nat.zero_le _
  omega

theorem dep_input (C : Circuit) (N j : ℕ) (hj : j < N) : (C.depths N).getD j 0 = 0 := by
  rw [depths_eq, gfold_stable _ _ _ _ _ (by simpa using hj)]
  simp [List.getD_eq_getElem?_getD, hj]

theorem dep_K {n k : ℕ} (hn : 3 ≤ n) (hk : k < 2 * T n - 1) :
    ((circ n).depths (2 * T n)).getD (2 * T n + k) 0 ≤ 1 := by
  have hE := T_three hn
  obtain ⟨u, v, huv, hu, hv, hg⟩ := gate_K (by omega) hk
  have := dep_le _ _ _ _ hg 0 (by
    intro j hj _
    have : j < 2 * T n := by
      simp only [kg, List.mem_cons, List.mem_map, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hj
      rcases hj with rfl | ⟨b, ⟨hb, hb1, hb2⟩, rfl⟩
      · have := pid_lt huv hu hv; omega
      · have := pid_lt hb2 hb hv; omega
    rw [dep_input _ _ _ this])
  omega

theorem dep_G {n q : ℕ} (hn : 3 ≤ n) (hq : q < T n) :
    ((circ n).depths (2 * T n)).getD (2 * T n + (2 * T n - 1 + q)) 0 ≤ 2 := by
  have hE := T_three hn
  obtain ⟨a, b, hab, hb, hg⟩ := gate_GG' (by omega) hq
  have := dep_le _ _ _ _ hg 1 (by
    intro j hj _
    rcases gg_inputs hn hab hb hj with h | ⟨h1, h2⟩
    · rw [dep_input _ _ _ h]; omega
    · have := dep_K hn (show j - 2 * T n < 2 * T n - 1 by omega)
      rwa [Nat.add_sub_cancel' h1] at this)
  omega

theorem dep_out {n : ℕ} (hn : 3 ≤ n) : (circ n).depth (2 * T n) ≤ 3 := by
  have hE := T_three hn
  unfold Circuit.depth
  rw [show (circ n).output = 2 * T n + (3 * T n - 1) by simp only [circ]; omega]
  have := dep_le _ _ _ _ (gate_out (n := n) (by omega)) 2 (by
    intro j hj _
    simp only [outg] at hj
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
    rw [List.mem_range] at hq
    rw [show 4 * T n - 1 + q = 2 * T n + (2 * T n - 1 + q) by omega]
    exact dep_G hn hq)
  omega

theorem tri_edge {x : List Bool} {a b c i j : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (eab : x.getD (pid a b) false = true) (eac : x.getD (pid a c) false = true)
    (ebc : x.getD (pid b c) false = true)
    (hi : i = a ∨ i = b ∨ i = c) (hj : j = a ∨ j = b ∨ j = c) (hij : i < j) :
    x.getD (j * (j - 1) / 2 + i) false = true := by
  have e : j * (j - 1) / 2 + i = pid i j := (pid_lt' hij).symm
  rw [e]
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    first | omega | assumption | (rw [pid_comm _ _ (by omega)]; exact ‹_›)

end PEqualNP.Outside.L_clb_859

open PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_clb_859 in
theorem PEqualNP.Outside.L_clb_859 : (
  ∀ (n : ℕ), 3 ≤ n →
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧
      C.depth (2 * n.choose 2) ≤ 3 ∧
      (2 * n.choose 2 ≤ C.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[C.output - 2 * n.choose 2]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧
      C.size ≤ 3 * n.choose 2 ∧
      (∀ x : List Bool, x.length = n.choose 2 →
        C.eval (x ++ x.map (fun b => !b)) = true →
        ∃ S : Finset (Fin n), S.card = 3 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ∧
      (∀ x : List Bool, x.length = n.choose 2 → x.count true = 3 →
        (∃ S : Finset (Fin n), S.card = 3 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) →
        C.eval (x ++ x.map (fun b => !b)) = true)
  ) := by
  intro n hn
  have hT : n.choose 2 = T n := Nat.choose_two_right n
  have hE := T_three hn
  rw [hT]
  refine ⟨circ n, circ_ops n, dep_out hn, ⟨by simp only [circ]; omega, outg n, ?_, rfl⟩,
    (circ_size n (by omega)).le, ?_, ?_⟩
  · rw [show (circ n).output - 2 * T n = 3 * T n - 1 by simp only [circ]; omega]
    exact gate_out (by omega)
  · intro x hx h
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc, eab, eac, ebc⟩ := sound hn hx h
    refine ⟨{⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩}, ?_, ?_⟩
    · rw [Finset.card_eq_three]
      refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ?_, ?_, ?_, rfl⟩
      · intro h; exact hab (congrArg Fin.val h)
      · intro h; exact hac (congrArg Fin.val h)
      · intro h; exact hbc (congrArg Fin.val h)
    · intro i hi j hj hij
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      apply tri_edge hab hac hbc eab eac ebc _ _ hij
      · rcases hi with rfl | rfl | rfl <;> simp
      · rcases hj with rfl | rfl | rfl <;> simp
  · intro x hx h3 ⟨S, hS, hE'⟩
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.1 hS
    have ed : ∀ i ∈ ({u, v, w} : Finset (Fin n)), ∀ j ∈ ({u, v, w} : Finset (Fin n)), i ≠ j →
        x.getD (pid i j) false = true := by
      intro i hi j hj hne
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
      · rw [pid_lt' h]; exact hE' i hi j hj h
      · rw [pid_comm _ _ (by omega), pid_lt' h]; exact hE' j hj i hi h
    have euv := ed u (by simp) v (by simp) huv
    have euw := ed u (by simp) w (by simp) huw
    have evw := ed v (by simp) w (by simp) hvw
    have huv' : (u : ℕ) ≠ v := fun h => huv (Fin.ext h)
    have huw' : (u : ℕ) ≠ w := fun h => huw (Fin.ext h)
    have hvw' : (v : ℕ) ≠ w := fun h => hvw (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne huv' with h | h
    · exact complete hn hx h3 h v.2 w.2 (Ne.symm huw') (Ne.symm hvw') euv euw evw
    · refine complete hn hx h3 h u.2 w.2 (Ne.symm hvw') (Ne.symm huw') ?_ evw euw
      rw [pid_comm _ _ (Ne.symm huv')]; exact euv
