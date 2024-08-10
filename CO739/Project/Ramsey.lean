import Mathlib.Tactic
import Mathlib.Order.Filter.Basic

open Set
open Classical

/-
general overview of algorithm:
  S ← ℕ
  l ← []

  loop:
    x ← S.min
    l ← l ++ [x] -- that is, append x to l
    S ← S.erase x

    -- now, either Infinite {y ∈ S | P x y} or Infinite {y ∈ S | ¬ P x y}
    if Infinite {y ∈ S | P x y}:
      -- then we filter out all y's that don't satisfy P x y
      S ← S \ {y ∈ S | ¬ P x y}
    else:
      -- then we filter out all y's that do satisfy P x y
      S ← S \ {y ∈ S | P x y}

at the end of each iteration, S is Infinite, thus in the limit, l will be Infinite in size

for any x ∈ l, either Infinite {y | x < y ∧ P x y} or Infinite {y | x < y ∧ ¬ P x y}
we can colour all x's of the first category Red and the second category Blue
by pigeonhole, there will be either Infinite Red coloured x's or Infinite Blue coloured x's
this directly gives us the (a : ℕ → ℕ) needed for our ramseyGraph theorem
-/

def IsRed  (P : ℕ → ℕ → Prop) (S : Set ℕ) (a : ℕ) := {b : S | P a b}.Infinite
def IsBlue (P : ℕ → ℕ → Prop) (S : Set ℕ) (a : ℕ) := {b : S | ¬ P a b}.Infinite

-- for any element of an infinite set, either IsRed or IsBlue
theorem IsRed_or_IsBlue
    (P : ℕ → ℕ → Prop) {S : Set ℕ} (a : ℕ) (hS : S.Infinite) :
    IsRed P S a ∨ IsBlue P S a := by
  obtain (h|h) := Classical.em (IsRed P S a)
  · left; assumption
  right
  simp only [IsRed, IsBlue] at *
  simp only [not_infinite] at h
  have : {b : S | P a b} = {b : S | ¬ P a b}ᶜ := by
    ext b
    constructor <;> intro hb
    · tauto
    simp only [mem_compl_iff, mem_setOf_eq, not_not] at hb
    exact hb
  rw [this] at h; clear this
  replace hS : Infinite ↑S := by
    constructor
    simp only [Set.Infinite, Set.Finite] at hS
    exact hS
  apply Set.infinite_of_finite_compl h

set_option pp.proofs true 
set_option pp.proofs.withType true

-- we will be implementing the algorithm with a step function, that steps through one iteration
-- of the loop.

-- it will return the minimum element of S and the newly filtered S
noncomputable def step (P : ℕ → ℕ → Prop) {S : Set ℕ} (hS : S.Infinite) : ℕ × Set ℕ := by
  have S_nonempty : ∃ a, a ∈ S := Set.Infinite.nonempty hS
  set a := Nat.find S_nonempty
  refine ⟨a, ?_⟩
  set S' := S \ {a}

  if IsRed P S' a then
    exact {b ∈ S' | P a b}
  else 
    exact {b ∈ S' | ¬P a b}

-- proof that the returned natural is indeed the minimum of the input set
lemma step_min {P : ℕ → ℕ → Prop} {S : Set ℕ} (hS : S.Infinite) :
     ∀ b ∈ S, (step P hS).1 ≤ b := by
  intro b hb
  have S_nonempty : ∃ a, a ∈ S := Set.Infinite.nonempty hS
  change Nat.find S_nonempty ≤ b -- by definition
  exact Nat.find_min' S_nonempty hb

-- proof that the returned set is a subset of the input set
lemma step_subset {P : ℕ → ℕ → Prop} {S : Set ℕ} (hS : S.Infinite) :
    (step P hS).2 ⊆ S := by 
  set a := (step P hS).1 
  set S' := S \ {a}
  have S'_subset : S' ⊆ S := diff_subset S {a} 
  simp only [step]
  split_ifs with h  
  · change {b ∈ S' | P a b} ⊆ S
    intro b hb
    apply S'_subset
    exact mem_of_mem_inter_left hb
  change {b ∈ S' | ¬P a b} ⊆ S 
  intro b hb
  apply S'_subset 
  exact mem_of_mem_inter_left hb

-- proof that the returned set is specifically a subset of the input set without the minimum element
lemma step_subset' {P : ℕ → ℕ → Prop} {S : Set ℕ} (hS : S.Infinite) :
    (step P hS).2 ⊆ S \ {(step P hS).1} := by 
  set a := (step P hS).1 
  set S' := S \ {a} 
  simp only [a, S', step]
  split_ifs with h
  · change {b ∈ S' | P a b} ⊆ S'
    exact sep_subset S' fun x ↦ P a x
  change {b ∈ S' | ¬P a b} ⊆ S'
  exact sep_subset S' fun x ↦ ¬P a x

-- proof that the returned set is infinite 
lemma step_infinite {P : ℕ → ℕ → Prop} {S : Set ℕ} (hS : S.Infinite) :
    (step P hS).2.Infinite := by 
  set a := (step P hS).1 
  set S' := S \ {a}
  simp only [step]
  split_ifs with h 
  · change IsRed P S' a at h
    simp only [IsRed] at h
    change {b ∈ S' | P a b}.Infinite
    have : {b : S' | P a b} = {b ∈ S' | P a b} := by
      ext b; constructor <;> intro hb
      · replace hb : P a b ∧ b ∈ S' := by simp at hb; assumption 
        exact hb.symm 
      simp only [mem_setOf_eq] at hb 
      suffices P a b ∧ b ∈ S' by simpa
      exact hb.symm 
    rw [←this]; clear this 
    refine Set.Infinite.image ?_ h
    exact injOn_subtype_val 

  -- exact same on the other side, using IsRed_or_IsBlue to change 
  -- ¬IsRed P S' to IsBlue P S'
  change ¬IsRed P S' a at h
  have S'_infinite := Set.Infinite.diff hS (finite_singleton a)
  replace h : IsBlue P S' a := by 
    have := IsRed_or_IsBlue P a S'_infinite
    exact or_iff_not_imp_left.mp this h 
  change {b ∈ S' | ¬P a b}.Infinite
  simp only [IsBlue] at h
  have : {b : S' | ¬P a b} = {b ∈ S' | ¬P a b} := by 
    ext b; constructor <;> intro hb
    · replace hb : ¬P a b ∧ b ∈ S' := by simp at hb; assumption 
      exact hb.symm 
    simp only [mem_setOf_eq] at hb
    suffices ¬P a b ∧ b ∈ S' by simpa 
    exact hb.symm 
  rw [←this]; clear this
  exact Set.Infinite.image injOn_subtype_val h

-- proof that the returned x is less than all elements of the new S
lemma step_lt {P : ℕ → ℕ → Prop} {S : Set ℕ} (hS : S.Infinite) :
    ∀ b ∈ (step P hS).2, (step P hS).1 < b := by
  intro b hb
  set a := (step P hS).1
  set S' := S \ {a}
  set T := (step P hS).2 
  have a_le_b : a ≤ b := by
    refine step_min hS b ?_
    exact step_subset hS hb
  have a_ne_b : a ≠ b := by 
    intro hne
    replace hb : b ∈ S \ {a} := step_subset' hS hb
    apply ((Set.mem_diff _).mp hb).2
    tauto
  exact lt_of_le_of_ne a_le_b a_ne_b

-- Here, we define a helper step function that incorporates a proof of the infiniteness
-- of the returned set as well, in preparation for the recursive step. 
noncomputable def step' (P : ℕ → ℕ → Prop) {S : Set ℕ} (hS : S.Infinite) :
    ℕ × (T : Set ℕ) ×' T.Infinite := by 
  set ans := step P hS
  exact ⟨ans.1, ans.2, step_infinite hS⟩
-- We also define some helper functions to more easily retrieve the components of the return
noncomputable def step'_val (P : ℕ → ℕ → Prop) {S : Set ℕ} (hS : S.Infinite) : ℕ := 
  (step' P hS).1
noncomputable def step'_set (P : ℕ → ℕ → Prop) {S : Set ℕ} (hS : S.Infinite) : Set ℕ := 
  (step' P hS).2.1 
noncomputable def step'_infinite (P : ℕ → ℕ → Prop) {S : Set ℕ} (hS : S.Infinite) : 
    (step'_set P hS).Infinite := 
  (step' P hS).2.2

-- We can now finally convert our step function into a function on the naturals (!!)
noncomputable def ramsey (P : ℕ → ℕ → Prop) (n : ℕ) : ℕ × (T : Set ℕ) ×' T.Infinite := by
  induction n
  case zero => exact step' P infinite_univ 
  case succ _ ih => exact step' P ih.2.2

-- Ditto for helper functions.
noncomputable def ramsey_val (P : ℕ → ℕ → Prop) (n : ℕ) : ℕ := (ramsey P n).1
noncomputable def ramsey_set (P : ℕ → ℕ → Prop) (n : ℕ) : Set ℕ := (ramsey P n).2.1
noncomputable def ramsey_infinite (P : ℕ → ℕ → Prop) (i : ℕ) : 
    (ramsey_set P i).Infinite := (ramsey P i).2.2

-- At any step n, the set returned by ramsey P (succ n) is a subset of ramsey P n
lemma ramsey_subset_succ {P : ℕ → ℕ → Prop} (n : ℕ) : 
    ramsey_set P n.succ ⊆ ramsey_set P n := by
  intro a ha
  change a ∈ (step' P (ramsey_infinite P n)).2.1 at ha
  exact step_subset (ramsey_infinite P n) ha

-- We can extrapolate this to apply to (ramsey P (n + k) ⊆ ramsey P n), 
-- by simply iterating this succ property.
lemma ramsey_subset_add {P : ℕ → ℕ → Prop} (n k : ℕ) :
    ramsey_set P (n + k) ⊆ ramsey_set P n := by 
  induction k
  case zero => tauto
  case succ k ih => 
    change ramsey_set P (n + k).succ ⊆ ramsey_set P n
    refine subset_trans ?_ ih
    exact ramsey_subset_succ (n + k)

-- Thus, for any n < m, ramsey.set P m ⊆ ramsey.set P n
lemma ramsey_subset_lt {P : ℕ → ℕ → Prop} {n m : ℕ} (h : n < m) : 
    ramsey_set P m ⊆ ramsey_set P n := by 
  obtain ⟨k, hk⟩ := le_iff_exists_add.mp h.le
  rw [hk]
  exact ramsey_subset_add n k



theorem ramseyGraph (P : ℕ → ℕ → Prop) :
  ∃ a : ℕ → ℕ, StrictMono a ∧
    ((∀ {i j}, i < j → P (a i) (a j)) ∨ (∀ {i j}, i < j → ¬ P (a i) (a j))) :=
  sorry
