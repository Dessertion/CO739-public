import Mathlib.Tactic
import Mathlib.Order.Monotone.Basic

open Set
open Classical

/-

In this file, we aim to prove the `ramseyGraph` theorem that was left `sorry`ied for 
`WellQuasiOrder`:
```
theorem ramseyGraph (P : ℕ → ℕ → Prop) :
  ∃ a : ℕ → ℕ, StrictMono a ∧
    ((∀ {i j}, i < j → P (a i) (a j)) ∨ (∀ {i j}, i < j → ¬ P (a i) (a j)))
```

General overview of algorithm:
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

At the end of each iteration, S is Infinite, thus in the limit, l will be 
Infinite in size.

For any `x ∈ l`, `Infinite {y | x < y ∧ P x y}` or `Infinite {y | x < y ∧ ¬ P x y}`.
We can colour all `x`s of the first category `Red` and the second category Blue. 
By pigeonhole, there will be either Infinite `Red` coloured `x`s or Infinite Blue coloured `x`s.
Note that `∀ i j ∈ {y | x < y ∧ P x y}, i < j → P i j` and 
that `∀ i j ∈ {y | x < y ∧ ¬ P x y}, i < j → ¬ P i j`.
Thus, picking whichever set is Infinite gives us the `(a : ℕ → ℕ)` needed for our 
`ramseyGraph` theorem.
-/



def IsRed  (P : ℕ → ℕ → Prop) (a : ℕ) (S : Set ℕ) := {b : S | P a b}.Infinite
def IsBlue (P : ℕ → ℕ → Prop) (a : ℕ) (S : Set ℕ) := {b : S | ¬ P a b}.Infinite
/-
The colour predicate IsRed on a set `S` wrt `a : ℕ` means:
  `{b ∈ S | P a b}` is Infinite
(Resp. IsBlue means that `{b ∈ S | ¬P a b}` is Infinite.)

Despite the fact that it's first and foremost a predicate on a set, 
we've chosen to formalize it as explicitly taking (`a` : ℕ) and making no 
assertion that this `a` actually is the minimum element of `S`, as in the algorithm.

This is mainly for the sake of convenience in proof — it turns out to be quite useful to let
`a` be elements outside of `S` (though, they will still be connected in other ways).


Note also that though we *mean* `{b ∈ S | P a b}.Infinite`, we use 
`{b : ↑S | P a b}.Infinite` -- definitionally equivalent to
`{b : {x // x ∈ S} | P a b}.Infinite`. This is purely for the fact that in
this setting, `{b : ↑S | ¬P a b} = {b : ↑S | P a b}ᶜ` is now true by 
definition, which allows for easier proofs of Infiniteness/Finiteness.


Finally, though on paper we have two colours, Red and Blue, knowing that something is 
coloured Blue is actually far less important compared to knowing something is 
*not* Red. This is because `¬IsRed → IsBlue`, but the converse does *not* hold 
true (since there's nothing stopping a set from satisfying *both* `IsRed` and 
`IsBlue` at the same time). 

`IsBlue` really only comes into play one time, in the proof that every step of our
algorithm still returns an Infinite set.
-/

-- Useful lemma for converting from subtype.
lemma subtype_eq_subset {α : Type*} {S : Set α} (P : α → Prop) :
    {x : S | P x} = {x ∈ S | P x} := by
  ext x; constructor <;> intro h
  · replace h : P x ∧ x ∈ S := by simp at h; assumption
    exact h.symm
  suffices P x ∧ x ∈ S by simpa
  exact h.symm

-- If any set IsRed wrt a, then its superset is too.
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

/- 
For any element `a` of an Infinite set `S`, one of `IsRed S` or `IsBlue S`
holds wrt `a`.
-/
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

/- 
We will be implementing the algorithm by first implementing a step function 
that steps through one iteration of the loop, proving facts about this step
function, then collating it together to yield a function from `ℕ`.

Given a set `S` and a proof that `S` is Infinite, it will return the minimum 
element of `S` and the newly filtered `S`, as according to our algorithm.
(Note though, that rather than explicitly filtering out all unsatisfactory
candidates with a set difference, we instead directly include all satisfactory
candidates. The elements within are the same, regardless of method.)
-/
noncomputable def step (P : ℕ → ℕ → Prop) {S : Set ℕ} (hS : S.Infinite) : 
    ℕ × Set ℕ := by
  have S_nonempty : ∃ a, a ∈ S := Set.Infinite.nonempty hS
  /-
  Note that `Nat.find` always finds the minimum matching candidate. 
  Since the only condition is to be in `S`, `Nat.find` will give us the minimum
  element of `S`, as desired.
  -/
  set a := Nat.find S_nonempty
  refine ⟨a, ?_⟩
  set S' := S \ {a}

  if IsRed P a S' then
    exact {b ∈ S' | P a b}
  else
    exact {b ∈ S' | ¬P a b}

-- And some helper functions to make things easier to keep track of.
noncomputable def step_val (P : ℕ → ℕ → Prop) {S : Set ℕ} (hS : S.Infinite) : ℕ := 
  (step P hS).1
noncomputable def step_set (P : ℕ → ℕ → Prop) {S : Set ℕ} (hS : S.Infinite) : Set ℕ := 
  (step P hS).2

-- Proof `step_val` belongs in the input set `S`.
lemma step_mem {P : ℕ → ℕ → Prop} {S : Set ℕ} (hS : S.Infinite) :
    step_val P hS ∈ S := by
  have S_nonempty : ∃ a, a ∈ S := Set.Infinite.nonempty hS
  set a := Nat.find S_nonempty
  change a ∈ S
  exact Nat.find_spec (p := (fun a ↦ a ∈ S)) S_nonempty

-- Proof that `step_val` is indeed the minimum of the input set `S`.
lemma step_min {P : ℕ → ℕ → Prop} {S : Set ℕ} (hS : S.Infinite) :
     ∀ b ∈ S, step_val P hS ≤ b := by
  intro b hb
  have S_nonempty : ∃ a, a ∈ S := Set.Infinite.nonempty hS
  change Nat.find S_nonempty ≤ b -- by definition
  exact Nat.find_min' S_nonempty hb

-- Proof that `step_set` is a subset of the input set `S`.
lemma step_subset {P : ℕ → ℕ → Prop} {S : Set ℕ} (hS : S.Infinite) :
    step_set P hS ⊆ S := by
  set a := step_val P hS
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

-- Proof that `step_set` is specifically a subset of `S \ {step_val}`.
lemma step_subset' {P : ℕ → ℕ → Prop} {S : Set ℕ} (hS : S.Infinite) :
    step_set P hS ⊆ S \ {step_val P hS} := by
  set a := step_val P hS
  set S' := S \ {a}
  simp only [a, S', step_set, step]
  split_ifs with h
  · change {b ∈ S' | P a b} ⊆ S'
    exact sep_subset S' fun x ↦ P a x
  change {b ∈ S' | ¬P a b} ⊆ S'
  exact sep_subset S' fun x ↦ ¬P a x

-- Proof that `step_set` is Infinite. 
-- Thus, given any Infinite set `S`, `step_set` will be once more Infinite.
lemma step_infinite {P : ℕ → ℕ → Prop} {S : Set ℕ} (hS : S.Infinite) :
    (step_set P hS).Infinite := by
  set a := step_val P hS
  set S' := S \ {a}
  simp only [step_set, step]
  split_ifs with h 
  · change IsRed P a S' at h
    simp only [IsRed] at h
    change {b ∈ S' | P a b}.Infinite
    rw [←subtype_eq_subset _]
    refine Set.Infinite.image ?_ h
    exact injOn_subtype_val 

  /- Exact same on the other side, using IsRed_or_IsBlue to change 
  ¬IsRed P S' to IsBlue P S' -/
  change ¬IsRed P a S' at h
  have S'_infinite := Set.Infinite.diff hS (finite_singleton a)
  replace h : IsBlue P a S' := by
    have := IsRed_or_IsBlue P a S'_infinite
    exact or_iff_not_imp_left.mp this h 
  change {b ∈ S' | ¬P a b}.Infinite
  simp only [IsBlue] at h
  rw [←subtype_eq_subset (fun b ↦ ¬P a b)]
  exact Set.Infinite.image injOn_subtype_val h

-- Proof that `step_val` is strictly less than all elements of `step_set`.
lemma step_lt {P : ℕ → ℕ → Prop} {S : Set ℕ} (hS : S.Infinite) :
∀ b ∈ step_set P hS, step_val P hS < b := by
  intro b hb
  set a := step_val P hS
  set S' := S \ {a}
  set T := step_set P hS
  have a_le_b : a ≤ b := by
    refine step_min hS b ?_
    exact step_subset hS hb
  have a_ne_b : a ≠ b := by 
    intro hne
    replace hb : b ∈ S \ {a} := step_subset' hS hb
    apply ((Set.mem_diff _).mp hb).2
    tauto
  exact lt_of_le_of_ne a_le_b a_ne_b

/- 
Here, we get to an important part of why the algorithm works.

We show that: 
⬝ `step_isRed` : 
    if a step satisfies `IsRed step_val step_set`, then `∀ b ∈ step_set, P step_val b`
⬝ `step_not_isRed` : 
    if a step satisfies `¬IsRed step_val step_set`, then `∀ b ∈ step_set, ¬P step_val b`

Combine this with the facts that:
⬝ each `step_set` is a subset of the last, and
⬝ each `step_val` is an element of the previous `step_set`,
And we get that, 
  if a step satisfies `IsRed step_val step_set`, then, 
  letting `a ← step_val` for this step,
  *all subsequent* `step_val`s will satisfy `P a step_val`.
(Resp. `¬IsRed step_val step_set` and `¬P a step_val`.)

We will show `step_isRed` and `step_not_isRed` by first proving a version with stronger 
requirements (`step_isRed'` and `step_not_isRed'`), and relaxing to the final versions.
These two simpler versions are practically true by definition, given how we've set up the `step`
function.
-/
lemma step_isRed'
    {P : ℕ → ℕ → Prop} {S : Set ℕ} {hS : S.Infinite}
    (h : IsRed P (step_val P hS) (S \ {step_val P hS}))
    {b : ℕ} (hb : b ∈ step_set P hS) :
    P (step_val P hS) b := by
  simp only [step_val, step_set, step] at *
  split_ifs at hb with h'
  · exact hb.2
  contradiction

lemma step_not_isRed'
    {P : ℕ → ℕ → Prop} {S : Set ℕ} {hS : S.Infinite}
    (h : ¬IsRed P (step_val P hS) (S \ {step_val P hS}))
    {b : ℕ} (hb : b ∈ step_set P hS) :
    ¬P (step_val P hS) b := by
  simp only [step_set, step_val, step] at *
  split_ifs at hb with h'
  · contradiction
  exact hb.2

lemma step_isRed
    {P : ℕ → ℕ → Prop} {S : Set ℕ} (hS : S.Infinite)
    (h : IsRed P (step_val P hS) (step_set P hS))
    {b : ℕ} (hb : b ∈ step_set P hS) :
    P (step_val P hS) b := by
  refine step_isRed' ?_ hb
  refine IsRed_of_subset h ?_
  exact step_subset' hS

lemma step_not_isRed
    {P : ℕ → ℕ → Prop} {S : Set ℕ} (hS : S.Infinite)
    (h : ¬IsRed P (step_val P hS) (step_set P hS))
    {b : ℕ} (hb : b ∈ step_set P hS) :
    ¬P (step_val P hS) b := by
  -- This proof is a fair bit hairier, but still really just boils down to bash.
  refine step_not_isRed' ?_ hb
  set a := step_val P hS
  contrapose! h
  simp only [step_set, step]
  split_ifs with h'; swap
  · contradiction
  clear h' -- h' is duplicate of h
  change IsRed P a {b ∈ S \ {a} | P a b}
  have : step_set P hS = {b ∈ S \ {a} | P a b} := by
    unfold step_set step
    simp only
    split_ifs with h'; swap
    · contradiction
    rfl
  rw [←this]
  change {b : (step_set P hS) | P a b}.Infinite
  have prf : (step_set P hS).Infinite := step_infinite hS
  have is_same : {b : (step_set P hS) | P a b} = (step_set P hS) := by
    ext b; constructor <;> intro hb
    · replace hb : P a b ∧ b ∈ step_set P hS := by simp at hb; assumption
      exact hb.2
    suffices P a b ∧ b ∈ step_set P hS by simpa
    refine ⟨?_, hb⟩
    simp only [step_set, step] at hb
    split_ifs at hb with h'
    · exact hb.2
    contradiction
  rw [←is_same] at prf
  refine Set.Infinite.of_image Subtype.val prf

/- 
Here, we define a helper step function that incorporates a proof of the infiniteness
of the returned set as well, in preparation for the recursive step. 
-/
noncomputable def step' (P : ℕ → ℕ → Prop) {S : Set ℕ} (hS : S.Infinite) :
    ℕ × (T : Set ℕ) ×' T.Infinite :=
  ⟨step_val P hS, step_set P hS, step_infinite hS⟩
-- We also define some helper functions to more easily retrieve the components of the return
noncomputable def step'_val (P : ℕ → ℕ → Prop) {S : Set ℕ} (hS : S.Infinite) : ℕ := 
  (step' P hS).1
noncomputable def step'_set (P : ℕ → ℕ → Prop) {S : Set ℕ} (hS : S.Infinite) : Set ℕ := 
  (step' P hS).2.1 
noncomputable def step'_infinite (P : ℕ → ℕ → Prop) {S : Set ℕ} (hS : S.Infinite) : 
    (step'_set P hS).Infinite := 
  (step' P hS).2.2

/- 
We can now finally convert our step function into a function on the naturals!
This effectively gives us a function that takes in an index `n` and spits out what our state would
be on the `n`th iteration of our algorithm.
-/
noncomputable def iter (P : ℕ → ℕ → Prop) (n : ℕ) : ℕ × (T : Set ℕ) ×' T.Infinite := by
  induction n
  case zero => exact step' P infinite_univ 
  case succ _ ih => exact step' P ih.2.2

-- Ditto for helper functions.
noncomputable def iter_val (P : ℕ → ℕ → Prop) (n : ℕ) : ℕ := (iter P n).1
noncomputable def iter_set (P : ℕ → ℕ → Prop) (n : ℕ) : Set ℕ := (iter P n).2.1
noncomputable def iter_infinite (P : ℕ → ℕ → Prop) (i : ℕ) :
    (iter_set P i).Infinite := (iter P i).2.2

-- At any step n, the set returned by iter P (succ n) is a subset of iter P n
lemma iter_subset_succ {P : ℕ → ℕ → Prop} (n : ℕ) :
    iter_set P n.succ ⊆ iter_set P n := by
  intro a ha
  -- Unfold one step of the iteration to make obvious what's going on.
  change a ∈ step_set P (iter_infinite P n) at ha
  exact step_subset (iter_infinite P n) ha

/- We can extrapolate this to apply to (iter (n + k) ⊆ iter n), 
by simply iterating this succ property. -/
lemma iter_subset_add {P : ℕ → ℕ → Prop} (n k : ℕ) :
    iter_set P (n + k) ⊆ iter_set P n := by
  induction k
  case zero => tauto
  case succ k ih => 
    -- Restate in terms of succ for clarity
    change iter_set P (n + k).succ ⊆ iter_set P n
    refine subset_trans ?_ ih
    exact iter_subset_succ (n + k)

/- Thus, for any n < m, iter_set m ⊆ iter_set n, since 
n < m implies the existence of some k such that n + k = m. -/
lemma iter_subset_of_lt {P : ℕ → ℕ → Prop} {n m : ℕ} (h : n < m) :
    iter_set P m ⊆ iter_set P n := by
  obtain ⟨k, hk⟩ := le_iff_exists_add.mp h.le
  rw [hk]
  exact iter_subset_add n k

/- We can also use this same proof method to show that,
for any n < m, iter_val m ∈ iter_set n. -/
lemma iter_mem_succ {P : ℕ → ℕ → Prop} (n : ℕ) :
    iter_val P n.succ ∈ iter_set P n := by
  change step_val P (iter_infinite P n) ∈ iter_set P n
  have S_nonempty := Set.Infinite.nonempty (iter_infinite P n)
  exact Nat.find_spec (p := fun a ↦ a ∈ iter_set P n) S_nonempty

lemma iter_mem_add {P : ℕ → ℕ → Prop} (n k : ℕ) :
    iter_val P (n + k).succ ∈ iter_set P n := by
  refine iter_subset_add n k ?_
  exact iter_mem_succ (n + k)

lemma iter_mem_of_lt {P : ℕ → ℕ → Prop} {n m : ℕ} (h : n < m) :
    iter_val P m ∈ iter_set P n := by
  obtain ⟨k, hk1, hk2⟩ := lt_iff_exists_add.mp h
  cases k
  case zero => linarith [hk1]
  case succ k =>
    rw [hk2]
    exact iter_mem_add n k

-- And to show that iter_val is StrictMono.
lemma iter_lt_succ {P : ℕ → ℕ → Prop} (n : ℕ) :
    iter_val P n < iter_val P n.succ := by
  cases n
  case zero =>
    exact step_lt infinite_univ _ (iter_mem_succ 0)
  case succ n =>
    exact step_lt (iter_infinite P n) (iter_val P (n + 1).succ) (iter_mem_succ (n + 1))

lemma iter_lt_add {P : ℕ → ℕ → Prop} (n k : ℕ) :
    iter_val P n < iter_val P (n + k).succ := by
  induction k
  case zero => exact iter_lt_succ _
  case succ k ih => exact ih.trans (iter_lt_succ _)

lemma iter_lt_of_lt {P : ℕ → ℕ → Prop} {n m : ℕ} (h : n < m) :
    iter_val P n < iter_val P m := by
  obtain ⟨k, hk1, hk2⟩ := lt_iff_exists_add.mp h
  cases k
  case zero => linarith [hk1]
  case succ k =>
    rw [hk2]
    exact iter_lt_add n k

-- Slight restatement explicitly in terms of StrictMono.
lemma iter_val_strictMono {P : ℕ → ℕ → Prop} : StrictMono (iter_val P) := by
  intro a b hlt
  exact iter_lt_of_lt hlt

-- We now extrapolate `step_isRed` and `step_not_isRed` to their `iter` counterparts.
lemma iter_isRed
    {P : ℕ → ℕ → Prop} {n : ℕ}
    (h : IsRed P (iter_val P n) (iter_set P n))
    {m : ℕ} (hm : m ∈ iter_set P n) :
    P (iter_val P n) m := by
  unfold iter_val iter_set at *
  cases n
  case zero =>
    unfold iter at *
    simp only [Nat.recAux_zero] at * -- tell the recursion to recognize it's the base case
    refine step_isRed infinite_univ h hm
  case succ n =>
    change P (iter_val P n.succ) m
    change m ∈ iter_set P n.succ at hm
    change IsRed P (iter_val P n.succ) (iter_set P n.succ) at h
    refine step_isRed (iter_infinite P n) h hm

-- Ditto. A copy and paste job.
lemma iter_not_isRed
    {P : ℕ → ℕ → Prop} {n : ℕ}
    (h : ¬IsRed P (iter_val P n) (iter_set P n))
    {m : ℕ} (hm : m ∈ iter_set P n) :
    ¬P (iter_val P n) m := by
  unfold iter_val iter_set at *
  cases n
  case zero =>
    unfold iter at *
    simp only [Nat.recAux_zero] at * -- tell the recursion to recognize it's the base case
    refine step_not_isRed infinite_univ h hm
  case succ n =>
    change ¬P (iter_val P n.succ) m
    change m ∈ iter_set P n.succ at hm
    change ¬IsRed P (iter_val P n.succ) (iter_set P n.succ) at h
    refine step_not_isRed (iter_infinite P n) h hm


/- We can now use this to prove that if the `n`th `iter_set` `IsRed`,
it satisfies `∀ m, n < m → P (iter_val n) (iter_val m)`,and likewise if the 
`n`th `iter_set` `¬IsRed`, it satisfies `∀ m, n < m → ¬ P (iter_val n) (iter_val m)` -/
lemma iter_isRed_lt
    {P : ℕ → ℕ → Prop} {n : ℕ}
    (h : IsRed P (iter_val P n) (iter_set P n))
    {m : ℕ} (hlt : n < m) :
    P (iter_val P n) (iter_val P m) := by
  have h_mem : iter_val P m ∈ iter_set P n :=
    iter_mem_of_lt hlt
  exact iter_isRed h h_mem

lemma iter_not_isRed_lt
    {P : ℕ → ℕ → Prop} {n : ℕ}
    (h : ¬IsRed P (iter_val P n) (iter_set P n))
    {m : ℕ} (hlt : n < m) :
    ¬P (iter_val P n) (iter_val P m) := by
  have h_mem : iter_val P m ∈ iter_set P n :=
    iter_mem_of_lt hlt
  exact iter_not_isRed h h_mem

/- For every n, `IsRed (iter_set n)` or `¬IsRed (iter_set n)` holds by excluded-middle.
Since there are infinite n to draw upon, we know that at least one of
`{n | IsRed (iter_set n)}.Infinite` and `{n | ¬IsRed (iter_set n)}.Infinite`
must hold true by pigeonhole. -/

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

-- Specialized to our case.
lemma pigeonhole_argument (P : ℕ → ℕ → Prop) :
    {n | IsRed P (iter_val P n) (iter_set P n)}.Infinite ∨
    {n | ¬IsRed P (iter_val P n) (iter_set P n)}.Infinite :=
  infinite_pigeonhole _

/- To complete our proof, we first casework to determine which of
`{n | IsRed (iter_set n)}.Infinite` and `{n | ¬IsRed (iter_set n)}.Infinite` hold true.
WLOG, assume `{n | IsRed (iter_set n)}.Infinite`. 
We then simply equip `{n | IsRed (iter_set n)}` with a (strict) ordering (where `a 0` returns 
the smallest element of `{n | IsRed (iter_set n)}`, `a 1` returns the second-smallest, and so on) 
*et voila!*, we now have that `∀ i j, i < j → P (iter_val (a i)) (iter_val (a j))`! 
(resp. `∀ i j, i < j → ¬P (iter_val (a i)) (iter_val a j))`)

Thus, we prove an auxiliary lemma here that makes it easier to equip such an ordering.
To do this, we basically copy what we did for the `step` and `iter` functions, with all the
complexities relating to `IsRed` and `P` and so forth stripped away.

It ain't very pretty, but it's also not interesting.
-/
lemma infinite_natural_set_admits_strict_order
    {S : Set ℕ} (hS : S.Infinite) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ ∀ i, a i ∈ S := by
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
    case succ _ ih =>
      obtain ⟨_, _, T_inf⟩ := ih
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
  if h_inf : {n | IsRed P (iter_val P n) (iter_set P n)}.Infinite then
    obtain ⟨a, a_strictMono, ha⟩ := infinite_natural_set_admits_strict_order h_inf
    use (iter_val P ∘ a)
    refine ⟨StrictMono.comp iter_val_strictMono a_strictMono, ?_⟩
    left
    intro i j hlt
    have h_isRed : IsRed P (iter_val P (a i)) (iter_set P (a i)) :=
      ha i
    exact iter_isRed_lt h_isRed (a_strictMono hlt)
  else
    apply or_iff_not_imp_left.mp (pigeonhole_argument P) at h_inf
    obtain ⟨a, a_strictMono, ha⟩ := infinite_natural_set_admits_strict_order h_inf
    use (iter_val P ∘ a)
    refine ⟨StrictMono.comp iter_val_strictMono a_strictMono, ?_⟩
    right
    intro i j hlt
    have h_not_isRed : ¬IsRed P (iter_val P (a i)) (iter_set P (a i)) :=
      ha i
    exact iter_not_isRed_lt h_not_isRed (a_strictMono hlt)
