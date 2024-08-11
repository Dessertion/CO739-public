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

def IsRed  (P : ℕ → ℕ → Prop) (a : ℕ) (S : Set ℕ) := {b : S | P a b}.Infinite
def IsBlue (P : ℕ → ℕ → Prop) (a : ℕ) (S : Set ℕ) := {b : S | ¬ P a b}.Infinite

-- useful lemma for converting from subtype
lemma subtype_eq_subset {α : Type*} {S : Set α} (P : α → Prop) :
    {x : S | P x} = {x ∈ S | P x} := by
  ext x; constructor <;> intro h
  · replace h : P x ∧ x ∈ S := by simp at h; assumption
    exact h.symm
  suffices P x ∧ x ∈ S by simpa
  exact h.symm

-- if any set IsRed (resp. IsBlue) wrt a, then its superset is too.
lemma IsRed_of_subset
    {P : ℕ → ℕ → Prop} {a : ℕ} {S : Set ℕ}
    (hS : IsRed P a S)
    {T : Set ℕ} (hT : S ⊆ T) :
    IsRed P a T := by
  simp only [IsRed] at hS ⊢
  refine Set.Infinite.of_image Subtype.val ?_
  simp only [subtype_eq_subset _]
  have : {b ∈ S | P a b} ⊆ {b ∈ T | P a b} := by
    intro b hb
    simp only [mem_setOf_eq] at hb ⊢
    exact ⟨hT hb.1, hb.2⟩
  refine Set.Infinite.mono this ?_; clear this
  rw [←subtype_eq_subset _]
  refine Set.Infinite.image ?_ hS
  exact injOn_subtype_val

lemma IsBlue_of_subset
    {P : ℕ → ℕ → Prop} {a : ℕ} {S : Set ℕ}
    (hS : IsBlue P a S)
    {T : Set ℕ} (hT : S ⊆ T) :
    IsBlue P a T := by
  simp only [IsBlue] at hS ⊢
  refine Set.Infinite.of_image Subtype.val ?_
  simp only [subtype_eq_subset (fun b ↦ ¬P a b)]
  have : {b ∈ S | ¬P a b} ⊆ {b ∈ T | ¬P a b} := by
    intro b hb
    simp only [mem_setOf_eq] at hb ⊢
    exact ⟨hT hb.1, hb.2⟩
  refine Set.Infinite.mono this ?_; clear this
  rw [←subtype_eq_subset _]
  refine Set.Infinite.image ?_ hS
  exact injOn_subtype_val

-- for any element of an infinite set, either IsRed or IsBlue
theorem IsRed_or_IsBlue
    (P : ℕ → ℕ → Prop) (a : ℕ) {S : Set ℕ} (hS : S.Infinite) :
    IsRed P a S ∨ IsBlue P a S := by
  obtain (h|h) := Classical.em (IsRed P a S)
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

  if IsRed P a S' then
    exact {b ∈ S' | P a b}
  else 
    exact {b ∈ S' | ¬P a b}

noncomputable def step_val (P : ℕ → ℕ → Prop) {S : Set ℕ} (hS : S.Infinite) : ℕ :=
  (step P hS).1

noncomputable def step_set (P : ℕ → ℕ → Prop) {S : Set ℕ} (hS : S.Infinite) : Set ℕ :=
  (step P hS).2

-- Proof that step_val belongs in the input set
lemma step_mem {P : ℕ → ℕ → Prop} {S : Set ℕ} (hS : S.Infinite) :
    step_val P hS ∈ S := by
  have S_nonempty : ∃ a, a ∈ S := Set.Infinite.nonempty hS
  set a := Nat.find S_nonempty
  change a ∈ S
  exact Nat.find_spec (p := (fun a ↦ a ∈ S)) S_nonempty

-- proof that the returned natural is indeed the minimum of the input set
lemma step_min {P : ℕ → ℕ → Prop} {S : Set ℕ} (hS : S.Infinite) :
     ∀ b ∈ S, step_val P hS ≤ b := by
  intro b hb
  have S_nonempty : ∃ a, a ∈ S := Set.Infinite.nonempty hS
  change Nat.find S_nonempty ≤ b -- by definition
  exact Nat.find_min' S_nonempty hb

-- proof that the returned set is a subset of the input set
lemma step_subset {P : ℕ → ℕ → Prop} {S : Set ℕ} (hS : S.Infinite) :
    step_set P hS ⊆ S := by
  set a := (step P hS).1 
  set S' := S \ {a}
  have S'_subset : S' ⊆ S := diff_subset S {a} 
  simp only [step_set, step]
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
  · change IsRed P a S' at h
    simp only [IsRed] at h
    change {b ∈ S' | P a b}.Infinite
    rw [←subtype_eq_subset _]
    refine Set.Infinite.image ?_ h
    exact injOn_subtype_val 

  -- exact same on the other side, using IsRed_or_IsBlue to change 
  -- ¬IsRed P S' to IsBlue P S'
  change ¬IsRed P a S' at h
  have S'_infinite := Set.Infinite.diff hS (finite_singleton a)
  replace h : IsBlue P a S' := by
    have := IsRed_or_IsBlue P a S'_infinite
    exact or_iff_not_imp_left.mp this h 
  change {b ∈ S' | ¬P a b}.Infinite
  simp only [IsBlue] at h
  rw [←subtype_eq_subset (fun b ↦ ¬P a b)]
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

-- Two crucial proofs,
-- showing that IsRed step.1 S implies ∀ b ∈ step.2, P step.1 b,
-- and likewise that ¬IsRed step.1 S implies ∀ b ∈ step.2, P step.1 b
lemma step_isRed'
    {P : ℕ → ℕ → Prop} {S : Set ℕ} {hS : S.Infinite}
    (h : IsRed P (step P hS).1 (S \ {(step P hS).1}))
    {b : ℕ} (hb : b ∈ (step P hS).2) :
    P (step P hS).1 b := by
  simp only [step] at *
  split_ifs at hb with h'
  · exact hb.2
  contradiction

lemma step_not_isRed'
    {P : ℕ → ℕ → Prop} {S : Set ℕ} {hS : S.Infinite}
    (h : ¬IsRed P (step P hS).1 (S \ {(step P hS).1}))
    {b : ℕ} (hb : b ∈ (step P hS).2) :
    ¬P (step P hS).1 b := by
  simp only [step] at *
  split_ifs at hb with h'
  · contradiction
  exact hb.2

lemma step_isRed
    {P : ℕ → ℕ → Prop} {S : Set ℕ} (hS : S.Infinite)
    (h : IsRed P (step P hS).1 (step P hS).2)
    {b : ℕ} (hb : b ∈ (step P hS).2) :
    P (step P hS).1 b := by
  refine step_isRed' ?_ hb
  refine IsRed_of_subset h ?_
  exact step_subset' hS

lemma step_not_isRed
    {P : ℕ → ℕ → Prop} {S : Set ℕ} (hS : S.Infinite)
    (h : ¬IsRed P (step P hS).1 (step P hS).2)
    {b : ℕ} (hb : b ∈ (step P hS).2) :
    ¬P (step P hS).1 b := by
  refine step_not_isRed' ?_ hb
  set a := (step P hS).1
  contrapose! h
  simp only [step]
  split_ifs with h'; swap
  · contradiction
  clear h' -- h' is duplicate of h
  change IsRed P a {b ∈ S \ {a} | P a b}
  have : (step P hS).2 = {b ∈ S \ {a} | P a b} := by
    unfold step
    simp only
    split_ifs with h'; swap
    · contradiction
    rfl
  rw [←this]
  change {b : (step P hS).2 | P a b}.Infinite
  have prf : (step P hS).2.Infinite := step_infinite hS
  have is_same : {b : (step P hS).2 | P a b} = (step P hS).2 := by
    ext b; constructor <;> intro hb
    · replace hb : P a b ∧ b ∈ (step P hS).2 := by simp at hb; assumption
      exact hb.2
    suffices P a b ∧ b ∈ (step P hS).2 by simpa
    refine ⟨?_, hb⟩
    simp only [step] at hb
    split_ifs at hb with h'
    · exact hb.2
    contradiction
  rw [←is_same] at prf
  refine Set.Infinite.of_image Subtype.val prf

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
lemma ramsey_subset_of_lt {P : ℕ → ℕ → Prop} {n m : ℕ} (h : n < m) :
    ramsey_set P m ⊆ ramsey_set P n := by 
  obtain ⟨k, hk⟩ := le_iff_exists_add.mp h.le
  rw [hk]
  exact ramsey_subset_add n k

-- We can also use this same proof method to show that,
-- for any n < m, ramsey.val P m ∈ ramsey.set P n.
lemma ramsey_mem_succ {P : ℕ → ℕ → Prop} (n : ℕ) :
    ramsey_val P n.succ ∈ ramsey_set P n := by
  change step_val P (ramsey_infinite P n) ∈ ramsey_set P n
  have S_nonempty := Set.Infinite.nonempty (ramsey_infinite P n)
  exact Nat.find_spec (p := fun a ↦ a ∈ ramsey_set P n) S_nonempty

lemma ramsey_mem_add {P : ℕ → ℕ → Prop} (n k : ℕ) :
    ramsey_val P (n + k).succ ∈ ramsey_set P n := by
  refine ramsey_subset_add n k ?_
  exact ramsey_mem_succ (n + k)

lemma ramsey_mem_of_lt {P : ℕ → ℕ → Prop} {n m : ℕ} (h : n < m) :
    ramsey_val P m ∈ ramsey_set P n := by
  obtain ⟨k, hk1, hk2⟩ := lt_iff_exists_add.mp h
  cases k
  case zero => linarith [hk1]
  case succ k =>
    rw [hk2]
    exact ramsey_mem_add n k

-- And to show that ramsey_val is StrictMono
lemma ramsey_lt_succ {P : ℕ → ℕ → Prop} (n : ℕ) :
    ramsey_val P n < ramsey_val P n.succ := by
  cases n
  case zero =>
    exact step_lt infinite_univ _ (ramsey_mem_succ 0)
  case succ n =>
    exact step_lt (ramsey_infinite P n) (ramsey_val P (n + 1).succ) (ramsey_mem_succ (n + 1))

lemma ramsey_lt_add {P : ℕ → ℕ → Prop} (n k : ℕ) :
    ramsey_val P n < ramsey_val P (n + k).succ := by
  induction k
  case zero => exact ramsey_lt_succ _
  case succ k ih => exact ih.trans (ramsey_lt_succ _)

lemma ramsey_lt_of_lt {P : ℕ → ℕ → Prop} {n m : ℕ} (h : n < m) :
    ramsey_val P n < ramsey_val P m := by
  obtain ⟨k, hk1, hk2⟩ := lt_iff_exists_add.mp h
  cases k
  case zero => linarith [hk1]
  case succ k =>
    rw [hk2]
    exact ramsey_lt_add n k

-- Slight restatement in terms of StrictMono
lemma ramsey_val_strictMono {P : ℕ → ℕ → Prop} : StrictMono (ramsey_val P) := by
  intro a b hlt
  exact ramsey_lt_of_lt hlt

lemma ramsey_isRed
    {P : ℕ → ℕ → Prop} {n : ℕ}
    (h : IsRed P (ramsey_val P n) (ramsey_set P n))
    {m : ℕ} (hm : m ∈ ramsey_set P n) :
    P (ramsey_val P n) m := by
  unfold ramsey_val ramsey_set at *
  cases n
  case zero =>
    unfold ramsey at *
    simp only [Nat.recAux_zero] at * -- tell the recursion to recognize it's the base case
    refine step_isRed infinite_univ h hm
  case succ n =>
    change P (ramsey_val P n.succ) m
    change m ∈ ramsey_set P n.succ at hm
    change IsRed P (ramsey_val P n.succ) (ramsey_set P n.succ) at h
    refine step_isRed (ramsey_infinite P n) h hm

-- Ditto.
lemma ramsey_not_isRed
    {P : ℕ → ℕ → Prop} {n : ℕ}
    (h : ¬IsRed P (ramsey_val P n) (ramsey_set P n))
    {m : ℕ} (hm : m ∈ ramsey_set P n) :
    ¬P (ramsey_val P n) m := by
  unfold ramsey_val ramsey_set at *
  cases n
  case zero =>
    unfold ramsey at *
    simp only [Nat.recAux_zero] at * -- tell the recursion to recognize it's the base case
    refine step_not_isRed infinite_univ h hm
  case succ n =>
    change ¬P (ramsey_val P n.succ) m
    change m ∈ ramsey_set P n.succ at hm
    change ¬IsRed P (ramsey_val P n.succ) (ramsey_set P n.succ) at h
    refine step_not_isRed (ramsey_infinite P n) h hm


-- We can now use this to prove that if the nth ramsey_set IsRed,
-- it satisfies ∀ m, n < m → P (ramsey_val n) (ramsey_val m),
-- and likewise if the nth ramsey_set ¬IsRed,
-- it satisfies ∀ m, n < m → ¬ P (ramsey_val n) (ramsey_val m)

lemma ramsey_lt_isRed
    {P : ℕ → ℕ → Prop} {n : ℕ}
    (h : IsRed P (ramsey_val P n) (ramsey_set P n))
    {m : ℕ} (hlt : n < m) :
    P (ramsey_val P n) (ramsey_val P m) := by
  have h_mem : ramsey_val P m ∈ ramsey_set P n :=
    ramsey_mem_of_lt hlt
  exact ramsey_isRed h h_mem

lemma ramsey_lt_not_isRed
    {P : ℕ → ℕ → Prop} {n : ℕ}
    (h : ¬IsRed P (ramsey_val P n) (ramsey_set P n))
    {m : ℕ} (hlt : n < m) :
    ¬P (ramsey_val P n) (ramsey_val P m) := by
  have h_mem : ramsey_val P m ∈ ramsey_set P n :=
    ramsey_mem_of_lt hlt
  exact ramsey_not_isRed h h_mem

-- For every n, IsRed (ramsey_set n) or ¬IsRed (ramsey_set n) holds by excluded-middle.
-- Since there are infinite n to draw upon, we know that at least one of
-- {n | IsRed (ramsey_set n)}.Infinite and {n | ¬IsRed (ramsey_set n)}.Infinite
-- must hold true by pigeonhole.

lemma infinite_pigeonhole (P : ℕ → Prop) :
    {n | P n}.Infinite ∨
    {n | ¬ P n}.Infinite := by
  -- Case work with excluded-middle.
  obtain (h|h) := Classical.em {n | ¬ P n}.Infinite
  · -- Trivial case
    right; assumption
  left
  simp only [not_infinite] at h
  have : {n | ¬P n} = {n | P n}ᶜ := rfl
  rw [this] at h
  exact infinite_of_finite_compl h

lemma pigeonhole_argument (P : ℕ → ℕ → Prop) :
    {n | IsRed P (ramsey_val P n) (ramsey_set P n)}.Infinite ∨
    {n | ¬IsRed P (ramsey_val P n) (ramsey_set P n)}.Infinite :=
  infinite_pigeonhole _

lemma infinite_natural_set_admits_strict_order
    {S : Set ℕ} (hS : S.Infinite) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ ∀ i, a i ∈ S := by
  -- we do the same thing as our original step function, but with
  -- the extra condition of needing IsRed stripped away
  let s {S : Set ℕ} (hS : S.Infinite) : ℕ × (T : Set ℕ) ×' T.Infinite := by
    have S_nonempty := Set.Infinite.nonempty hS
    set x : ℕ := Nat.find S_nonempty
    set T := S \ {x}
    have T_inf : T.Infinite := by
      refine Set.Infinite.diff hS ?_
      exact finite_singleton x
    exact ⟨x, T, T_inf⟩
  have s_mem {S : Set ℕ} (hS : S.Infinite) : (s hS).1 ∈ S := by
    have S_nonempty := Set.Infinite.nonempty hS
    exact Nat.find_spec S_nonempty
  have s_subset {S : Set ℕ} (hS : S.Infinite) : (s hS).2.1 ⊆ S := by
    set x : ℕ := Nat.find (Set.Infinite.nonempty hS)
    set T := S \ {x}
    change T ⊆ S
    exact diff_subset S {x}
  have s_lt {S : Set ℕ} (hS : S.Infinite) :
      ∀ y ∈ (s hS).2.1, (s hS).1 < y := by
    intro y hy
    set x := (s hS).1
    have x_ne_y : x ≠ y := by
      contrapose! hy
      change y ∉ S \ {x}
      subst hy
      exact not_mem_diff_of_mem rfl
    have x_le_y : x ≤ y := by
      apply s_subset hS at hy
      exact Nat.find_min' (Set.Infinite.nonempty hS) hy
    exact lt_of_le_of_ne x_le_y x_ne_y
  let a' (i : ℕ) : ℕ × (T : Set ℕ) ×' T.Infinite := by
    induction i
    case zero => exact s hS
    case succ i ih =>
      obtain ⟨x, T, T_inf⟩ := ih
      exact s T_inf
  have a'_subset (i : ℕ) : (a' i).2.1 ⊆ S := by
    induction i
    case zero => exact s_subset hS
    case succ i ih =>
      refine subset_trans ?_ ih
      exact s_subset (a' i).2.2
  have a'_mem (i : ℕ) : (a' i).1 ∈ S := by
    cases i
    case zero => exact s_mem hS
    case succ i =>
      refine mem_of_mem_of_subset ?_ (a'_subset i)
      exact s_mem (a' i).2.2
  have a'_lt_succ (i : ℕ) : (a' i).1 < (a' i.succ).1 := by
    cases i
    case zero => exact s_lt hS (a' 1).1 (s_mem (a' 0).2.2)
    case succ i => exact s_lt (a' i).2.2 (a' (i + 1).succ).1 (s_mem (a' (i + 1)).2.2)
  have a'_lt_add (i k : ℕ) : (a' i).1 < (a' (i + k).succ).1 := by
    induction k
    case zero => exact a'_lt_succ i
    case succ k ih => exact ih.trans (a'_lt_succ _)
  have a'_lt_of_lt {i j : ℕ} (hlt : i < j) : (a' i).1 < (a' j).1 := by
    obtain ⟨k, hk1, hk2⟩ := lt_iff_exists_add.mp hlt
    cases k
    case zero => linarith [hk1]
    case succ k =>
      rw [hk2]
      exact a'_lt_add i k
  let a (i : ℕ) : ℕ := (a' i).1
  use a
  refine ⟨?_, a'_mem⟩
  intro i j hlt
  exact a'_lt_of_lt hlt


-- We are finally ready to tackle the final boss.
theorem ramseyGraph (P : ℕ → ℕ → Prop) :
  ∃ a : ℕ → ℕ, StrictMono a ∧
    ((∀ {i j}, i < j → P (a i) (a j)) ∨ (∀ {i j}, i < j → ¬ P (a i) (a j))) := by
  if h_inf : {n | IsRed P (ramsey_val P n) (ramsey_set P n)}.Infinite then
    obtain ⟨a, a_strictMono, ha⟩ := infinite_natural_set_admits_strict_order h_inf
    use (ramsey_val P ∘ a)
    refine ⟨StrictMono.comp ramsey_val_strictMono a_strictMono, ?_⟩
    left
    intro i j hlt
    have h_isRed : IsRed P (ramsey_val P (a i)) (ramsey_set P (a i)) :=
      ha i
    exact ramsey_lt_isRed h_isRed (a_strictMono hlt)
  else
    apply or_iff_not_imp_left.mp (pigeonhole_argument P) at h_inf
    obtain ⟨a, a_strictMono, ha⟩ := infinite_natural_set_admits_strict_order h_inf
    use (ramsey_val P ∘ a)
    refine ⟨StrictMono.comp ramsey_val_strictMono a_strictMono, ?_⟩
    right
    intro i j hlt
    have h_not_isRed : ¬IsRed P (ramsey_val P (a i)) (ramsey_set P (a i)) :=
      ha i
    exact ramsey_lt_not_isRed h_not_isRed (a_strictMono hlt)
