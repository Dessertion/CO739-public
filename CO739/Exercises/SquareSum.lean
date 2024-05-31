import Mathlib.Tactic
import Mathlib.Data.Int.NatPrime
import Mathlib.Data.Set.Card

/-
Here we are formalizing Zagier's 'one-sentence proof' that each prime congruent to one modulo four
is the sum of two squares. You can find it at

`https://en.wikipedia.org/wiki/Fermat%27s_theorem_on_sums_of_two_squares`

Even informally, there is quite a lot going on in the proof.

One of the challenges with formalizing is that, while it's a proof about natural numbers,
it uses subtraction, and the definition of subtraction in `ℕ` is awkward, since for example
`(4 : ℕ) - (17 : ℕ) = (0 : ℕ)`. There are ways to keep track of this carefully, but we
adopt the alternative approach of working in the integers, where subtraction behaves nicely
and the `ring` tactic works.

Another challenge is that we need to work with cardinality,
which requires thinking about finiteness. Finiteness is more complicated than you might think,
and in fact there are a few different notions of set cardinality.
The most commonly used one is `Finset.card` - a `Finset` is a 'bundled' finite set.
Some of the syntax for finsets is a bit complicated though, so we opt for
We use `Set.ncard`, which looks notationally more like what you would expect.

-/

open Nat

variable {p : Nat}

section Prime

/-
  A few lemmas about primality when working in the integers. What they say is simple enough,
  but the proofs are a bit in the weeds; just read and understand the statements.
-/

lemma Int.eq_one_or_eq_one_of_mul_prime {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hp : p.Prime)
    (hmnp : m * n = p) : m = 1 ∨ n = 1 := by
  lift m to ℕ using hm
  lift n to ℕ using hn
  by_contra! hmn
  exact Int.not_prime_of_int_mul (fun hm' ↦ hmn.1 <| by simpa [hm'])
    (fun hn' ↦ hmn.2 <| by simpa [hn']) hmnp hp

lemma Int.eq_or_eq_of_mul_prime {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hp : p.Prime)
    (hmnp : m * n = p) : (m = 1 ∧ n = p) ∨ (m = p ∧ n = 1) := by
  obtain (rfl | rfl) := Int.eq_one_or_eq_one_of_mul_prime hm hn hp hmnp
  · simp [← hmnp]
  simp [← hmnp]

lemma Int.square_not_prime (m : ℤ) (p : ℕ) (hmp : m^2 = p) : ¬ p.Prime := by
  have hp' : (m.natAbs)^2 = p := by
    zify; simp [← hmp]
  rw [← hp']
  exact Nat.Prime.not_prime_pow rfl.le

lemma Int.four_mul_not_prime (m : ℤ) (p : ℕ) (hmp : 4*m = p) : ¬ p.Prime := by
  lift m to ℕ using (by linarith)
  norm_cast at hmp
  rw [← hmp, Nat.prime_mul_iff]
  simp [(by decide : ¬ Nat.Prime 4)]


end Prime

section invo

variable {α : Type*}

/-- an involution is a function `f` with `f (f x) = x` for all `x`. -/
def IsInvolution (f : α → α) := ∀ a, f (f a) = a

open Classical in
lemma setOf_not_fixedPoint_even [Finite α] (f : α → α) (hf : IsInvolution f) :
    Even {x | f x ≠ x}.ncard := by
  -- don't worry about this for now.

  -- our method of attack:
  -- S := { x | f x ≠ x }
  -- get maximal subset of U of S for which f U ∩ U = ∅
  -- then, all x in S either in f U or U,
  -- and |f U| = |U|
  -- then |S| = |f U| + |U| = 2 |U|, therefore |S| even

  let S := { x | f x ≠ x }
  -- take care of case where S = ∅
  
  obtain (S_empty | S_nonempty) := em' S.Nonempty
  · rw [Set.not_nonempty_iff_eq_empty] at S_empty
    change Even S.ncard
    simp only [S_empty, Set.ncard_empty]; tauto

  let Ss := { U | U ⊆ S ∧ (∀ x, x ∈ U → x ∉ f '' U ) ∧ (∀ x, x ∈ f '' U → x ∉ U) }

  have Ss_nonempty : Ss.Nonempty := by
    obtain ⟨x, xS⟩ := S_nonempty
    use {x}
    simp only [Ss, Set.mem_setOf, Set.mem_singleton_iff, Set.singleton_subset_iff, Set.image_singleton]
    constructor
    · assumption
    constructor
    · rintro x rfl bad
      apply Membership.mem.out at xS
      tauto
    rintro x rfl
    exact xS.out

  have Ss_finite : Ss.Finite := Set.toFinite Ss

  let F (x : Set α) := x.image f

  have hyp_maximal_F := Set.Finite.exists_maximal_wrt F Ss Ss_finite Ss_nonempty
  obtain ⟨U, USs, U_isMaximal⟩ := hyp_maximal_F
  rw [Set.mem_setOf] at USs
  obtain ⟨U_sub_S, mem_U_imp_not_mem_fU, mem_fU_imp_not_mem_U⟩ := USs

  have f_injective : Function.Injective f := Function.LeftInverse.injective hf

  have not_mem_U_imp_mem_fU : ∀ x ∈ S, x ∉ U → x ∈ f '' U := by
    intro x xS not_xU
    by_contra not_xfU

    let U' := insert x U
    have fU_le_fU' : f '' U ≤ f '' U' := by
      apply Set.image_subset; tauto

    have U'_mem_Ss : U' ∈ Ss := by
      simp only [Ss, U', Set.mem_setOf]
      constructor
      · intro y yU'
        obtain (rfl|yU) := yU'
        · assumption
        exact U_sub_S yU
      have solver (y : α) (yU' : y ∈ U') (yfU' : y ∈ f '' U') : False := by
        obtain (rfl|yU) := yU'
        · obtain ⟨z, zU', heq⟩ := yfU'
          obtain (rfl|zU) := zU'
          · exact xS.out heq
          apply not_xfU
          use z,zU,heq

        have not_yfU := mem_U_imp_not_mem_fU _ yU
        obtain ⟨z, zU', heq⟩ := yfU'
        obtain (rfl|zU) := zU'
        · apply not_xfU
          use y, yU
          apply congr_arg f at heq; rw [hf] at heq
          tauto

        apply not_yfU
        rw [Set.mem_image]
        use z
      constructor
      · intro y yU' yfU'
        exact solver y yU' yfU'
      intro y yfU' yU'
      exact solver y yU' yfU'

    specialize U_isMaximal U' U'_mem_Ss fU_le_fU'
    simp only [F] at U_isMaximal

    have not_fxfU : f x ∉ f '' U := by
      intro fxfU
      obtain ⟨y, yU, heq⟩ := fxfU
      rw [f_injective.eq_iff] at heq
      rw [heq] at yU
      exact not_xU yU

    have fxfU' : f x ∈ f '' U' := by
      rw [f_injective.mem_set_image]; tauto

    rw [U_isMaximal] at not_fxfU
    exact not_fxfU fxfU'

  have one_or_other : ∀ x ∈ S, x ∈ f '' U ∨ x ∈ U := by
    intro x xS
    obtain (h|h) := em' (x ∈ U)
    · left; exact not_mem_U_imp_mem_fU x xS h
    right; exact h

  have equal_card : (f '' U).ncard = U.ncard := Set.ncard_image_of_injective U f_injective

  have fU_U_disjoint : (f '' U) ∩ U = ∅ := by
    by_contra hyp
    simp only [←Set.nonempty_iff_ne_empty] at hyp
    obtain ⟨x, xfU, xU⟩ := hyp
    exact mem_U_imp_not_mem_fU _ xU xfU

  have S_eq : S = f '' U ∪ U := by
    apply Set.eq_of_subset_of_subset
    · intro x xS
      simp only [Set.mem_union]
      exact one_or_other x xS
    intro x x_mem
    obtain (xfU|xU) := x_mem
    · have not_xU := mem_fU_imp_not_mem_U _ xfU
      obtain ⟨y, yU, heq⟩ := xfU
      apply congr_arg f at heq
      rw [hf] at heq
      subst heq
      intro heq
      rw [heq] at yU
      exact not_xU yU
    exact U_sub_S xU

  change Even (S.ncard + 0)
  rw [S_eq, ←Set.ncard_empty, ←fU_U_disjoint]
  rw [Set.ncard_union_add_ncard_inter, equal_card]
  simp only [even_add_self]

lemma not_fixedPoint_eq_fixedPoint_compl (f : α → α) : {x | f x ≠ x} = {x | f x = x}ᶜ := by
  apply Set.eq_of_subset_of_subset
  <;> (intro x hx ;
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at hx;
        tauto)

lemma ncard_fixedPoint_add_ncard_not_fixedPoint_eq
  [Finite α] (f : α → α) : {x | f x = x}.ncard + {x | f x ≠ x}.ncard = Nat.card α := by
  rw [not_fixedPoint_eq_fixedPoint_compl f]
  rw [Set.ncard_add_ncard_compl]

lemma even_iff_ncard_fixedPoint_even [Finite α] (f : α → α) (hf : IsInvolution f) :
    Even {x | f x = x}.ncard ↔ Even (Nat.card α) := by
  let FPs := {x | f x = x}
  let NFPs := {x | f x ≠ x}
  have NFPs_eq_FPs_compl : NFPs = FPsᶜ := not_fixedPoint_eq_fixedPoint_compl f
  have not_fixedPoint_even : Even NFPs.ncard := setOf_not_fixedPoint_even f hf
  rw [NFPs_eq_FPs_compl] at not_fixedPoint_even
  refine ⟨?fwd, ?bwd⟩
  case fwd =>
    intro fixedPoint_even
    change Even FPs.ncard at fixedPoint_even

    rw [←Set.ncard_add_ncard_compl FPs]
    exact Even.add fixedPoint_even not_fixedPoint_even
  case bwd =>
    intro α_even
    change Even FPs.ncard
    have hyp : FPs.ncard = FPs.ncard + FPsᶜ.ncard - FPsᶜ.ncard := Nat.eq_sub_of_add_eq rfl
    have hle : FPsᶜ.ncard ≤ Nat.card α := by
      rw [←Set.ncard_univ α]
      exact Set.ncard_le_ncard (Set.subset_univ FPsᶜ) Set.finite_univ
    rw [←Set.ncard_add_ncard_compl FPs] at α_even hle
    rw [hyp, Nat.even_sub hle]
    exact ⟨fun _ ↦ not_fixedPoint_even, fun _ ↦ α_even⟩

lemma odd_iff_ncard_fixedPoint_odd [Finite α] (f : α → α) (hf : IsInvolution f) :
    Odd {x | f x = x}.ncard ↔ Odd (Nat.card α) := by
  let FPs := {x | f x = x}
  let NFPs := {x | f x ≠ x}
  have NFPs_eq_FPs_compl : NFPs = FPsᶜ := not_fixedPoint_eq_fixedPoint_compl f
  have not_fixedPoint_even : Even NFPs.ncard := setOf_not_fixedPoint_even f hf
  rw [NFPs_eq_FPs_compl] at not_fixedPoint_even
  refine ⟨?fwd, ?bwd⟩
  case fwd =>
    intro fixedPoint_odd
    change Odd FPs.ncard at fixedPoint_odd

    rw [←Set.ncard_add_ncard_compl FPs]
    exact Even.odd_add not_fixedPoint_even fixedPoint_odd
  case bwd =>
    intro α_odd
    change Odd FPs.ncard
    have hyp : FPs.ncard = FPs.ncard + FPsᶜ.ncard - FPsᶜ.ncard := Nat.eq_sub_of_add_eq rfl
    have hle : FPsᶜ.ncard ≤ Nat.card α := by
      rw [←Set.ncard_univ α]
      exact Set.ncard_le_ncard (Set.subset_univ FPsᶜ) Set.finite_univ
    rw [←Set.ncard_add_ncard_compl FPs] at α_odd hle
    rw [hyp, Nat.odd_sub hle]
    exact ⟨fun _ ↦ not_fixedPoint_even, fun _ ↦ α_odd⟩
end invo

section Triple

/-
The type of triples of nonnegative integers `x,y,z` with `x² + 4yz = p`.
These are what make Zagier's proof work. They are the
-/
@[ext] structure Triple (p : ℕ) where
  (x : ℤ)
  (hx : 0 ≤ x)
  (y : ℤ)
  (hy : 0 ≤ y)
  (z : ℤ)
  (hz : 0 ≤ z)
  (h_eq : x^2 + 4 * y * z = p)

def SumPairs (n : ℕ) := {(x, y) | x + y = n}

def SumPairs.to_fin {n : ℕ} (x : SumPairs n) : Fin (n + 1) := by
  simp only [SumPairs, Set.coe_setOf] at x
  obtain ⟨x, hx⟩ := x
  apply Fin.mk x.1
  exact lt_of_le_of_lt (le.intro hx) (lt_add_one n)

def SumPairs.of_fin {n : ℕ} (x : Fin (n + 1)) : SumPairs n := by
  obtain ⟨x, hx⟩ := x
  apply le_of_lt_succ at hx
  use (x, n-x), add_sub_of_le hx

def SumPairs.equiv_fin {n : ℕ} : SumPairs n ≃ Fin (n + 1) := by
  constructor
  case toFun => exact to_fin
  case invFun => exact of_fin
  case left_inv =>
    intro x
    simp only [SumPairs, Set.coe_setOf] at x
    obtain ⟨x, hx⟩ := x
    simp only [to_fin, of_fin, Subtype.mk.injEq]
    ext
    · rfl
    simp only
    exact (Nat.eq_sub_of_add_eq' hx).symm
  case right_inv =>
    intro ⟨x, hx⟩
    simp only [to_fin, of_fin]

lemma SumPairs.ncard_eq {n : ℕ} : (SumPairs n).ncard = n + 1 := by
  have card_eq_ncard : Nat.card ↑(SumPairs n) = (SumPairs n).ncard := Set.Nat.card_coe_set_eq (SumPairs n)
  rw [←card_eq_ncard]
  exact Nat.card_eq_of_equiv_fin SumPairs.equiv_fin

instance SumPairs.instFinite {n : ℕ} : Finite (SumPairs n) :=
  Finite.intro SumPairs.equiv_fin

def PairsUpTo (n : ℕ) := {(x, y) : ℕ × ℕ | x ≤ n ∧ y ≤ n}

def PairsUpTo.to_prod_fin_fin {n : ℕ} (x : PairsUpTo n) : Fin (n + 1) × Fin (n + 1) := by
  simp only [PairsUpTo, Set.coe_setOf] at x
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩⟩ := x
  simp only at hx hy
  apply lt_of_le_of_lt (c := n + 1) at hx; specialize hx (lt_add_one n)
  apply lt_of_le_of_lt (c := n + 1) at hy; specialize hy (lt_add_one n)
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩

def PairsUpTo.of_prod_fin_fin {n : ℕ} (x : Fin (n + 1) × Fin (n + 1)) : PairsUpTo n := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := x
  apply le_of_lt_succ at hx
  apply le_of_lt_succ at hy
  simp only [PairsUpTo, Set.coe_setOf]
  constructor
  case val => exact ⟨x, y⟩
  case property => exact ⟨hx, hy⟩
  -- use ⟨x, y⟩

set_option pp.proofs true in
def PairsUpTo.equiv_prod_fin_fin {n : ℕ} : PairsUpTo n ≃ Fin (n + 1) × Fin (n + 1) := by
  constructor
  case toFun => exact to_prod_fin_fin
  case invFun => exact of_prod_fin_fin
  case left_inv =>
    intro x
    simp only [PairsUpTo, Set.coe_setOf] at x
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩⟩ := x
    simp only at hx hy
    simp only [to_prod_fin_fin, of_prod_fin_fin, id_eq]
  case right_inv =>
    intro ⟨x, y⟩
    simp only [to_prod_fin_fin, of_prod_fin_fin, id_eq, Fin.eta, Prod.mk.eta]
    -- ????????????????? this somehow gets lean to actually compute
    let ⟨_, _⟩ := (of_prod_fin_fin (x, y)).property
    simp only

noncomputable def PairsUpTo.equiv_fin {n : ℕ} : PairsUpTo n ≃ Fin ((n + 1) * (n + 1)) := by
  apply equiv_prod_fin_fin.trans
  have card_prod_eq : Fintype.card (Fin (n + 1) × Fin (n + 1)) = (n + 1) * (n + 1) := by
    rw [Fintype.card_prod]
    simp only [card_eq_fintype_card, Fintype.card_fin]
  have card_fin_eq : Fintype.card (Fin ((n + 1) * (n + 1))) = (n + 1) * (n + 1) := by
    exact Fintype.card_fin ((n + 1) * (n + 1))
  rw [←card_fin_eq] at card_prod_eq
  apply Fintype.equivOfCardEq; assumption

lemma PairsUpTo.ncard_eq {n : ℕ} : (PairsUpTo n).ncard = (n + 1) * (n + 1) := by
  rw [←Set.Nat.card_coe_set_eq (PairsUpTo n)]
  exact Nat.card_eq_of_equiv_fin equiv_fin

instance PairsUpTo.instFinite {n : ℕ} : Finite (PairsUpTo n) :=
  Finite.intro equiv_fin

def SquaresLE (n : ℕ) := { x | x * x ≤ n }

lemma SquaresLE.nonempty {n : ℕ} : (SquaresLE n).Nonempty := by
  use 0
  simp only [SquaresLE, Set.mem_setOf, mul_zero, Nat.zero_le]

lemma SquaresLE.bounded {n : ℕ} : ∀ x, n < x → x ∉ SquaresLE n := by
  intro x hlt xS
  simp only [SquaresLE, Set.mem_setOf] at xS
  rw [←Nat.mul_self_lt_mul_self_iff] at hlt
  refine (lt_of_le_of_lt ?_ (hlt.trans_le xS)).ne rfl
  exact Nat.le_mul_self n

lemma SquaresLE.subset_interval {n : ℕ} : SquaresLE n ⊆ Set.Ico 0 (n + 1) := by
  intro x xS
  simp only [SquaresLE, Set.mem_setOf, Set.Ico]
  refine ⟨Nat.zero_le x, ?_⟩
  by_contra hyp
  apply lt_of_succ_le ∘ le_of_not_lt at hyp
  apply SquaresLE.bounded x hyp xS

instance SquaresLE.instFinite {n : ℕ} : Finite (SquaresLE n) := by
  let I := Set.Ico 0 (n + 1)
  have I_finite : Finite I := by
    apply Finite.of_fintype
  apply Set.Finite.subset I_finite SquaresLE.subset_interval

def ProdPairs (n : ℕ) := { (x, y) | 4 * x * y = n }

/-- There are only finitely many such triples for a given `p`. Don't worry about the proof for now.-/
-- note, needs to be x,y,z > 0
-- otherwise, if x^2 = p, then infinite y,z
-- thus, easier to just stipulate p prime, which ensures x,y,z > 0
instance Triple.prime_isFinite {p : ℕ} (hp : p.Prime) : Finite (Triple p) := sorry

def Triple.xpos (t : Triple p) (hp : p.Prime) : 0 < t.x := by
  refine t.hx.lt_of_ne ?_
  intro h0
  have hmul := t.h_eq
  simp only [← h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    mul_assoc] at hmul
  exact Int.four_mul_not_prime _ _ hmul hp

def Triple.ypos (t : Triple p) (hp : p.Prime) : 0 < t.y := by
  apply t.hy.lt_of_ne
  intro h0
  have hmul := t.h_eq
  simp only [← h0, mul_zero, zero_mul, add_zero] at hmul
  exact Int.square_not_prime t.x p hmul hp

def Triple.zpos (t : Triple p) (hp : p.Prime) : 0 < t.z := by
  apply t.hz.lt_of_ne
  intro h0
  have hmul := t.h_eq
  simp only [← h0, mul_zero, zero_mul, add_zero] at hmul
  exact Int.square_not_prime t.x p hmul hp

/-- Define the obvious involution which swaps the values of `y` and `z`. -/
def flipInv (p : ℕ) (t : Triple p) : Triple p where
  x := t.x
  hx := t.hx
  y := t.z
  hy := t.hz
  z := t.y
  hz := t.hy
  h_eq := by
    simp_rw [← t.h_eq]
    conv in 4 * t.z * t.y => rw [mul_assoc]; right; rw [mul_comm]
    conv in 4 * (t.y * t.z) => rw [←mul_assoc]

/-- Show it is an involution. -/
theorem flipInv_involution (p : ℕ) : IsInvolution (flipInv p) := by
  intro t; rfl

/-
Before defining Zagier's weird involution, we define predicates corresponding to the case split.
This allows us to separate the computation from the logic a bit more easily.
-/

def TypeOne (t : Triple p) := t.x ≤ t.y - t.z

def TypeTwo (t : Triple p) := t.y - t.z < t.x ∧ t.x < 2 * t.y

def TypeThree (t : Triple p) := 2 * t.y ≤ t.x

lemma typeThree_of_not_typeOne_typeTwo (t : Triple p) (hnt1 : ¬ TypeOne t) (hnt2 : ¬ TypeTwo t) :
    TypeThree t := by
  rw [TypeOne, not_le] at hnt1
  rw [TypeTwo, not_and, not_lt] at hnt2
  unfold TypeThree
  exact hnt2 hnt1

lemma TypeTwo.not_typeOne {t : Triple p} (ht2 : TypeTwo t) : ¬ TypeOne t := by
  intro ht1
  exact (ht1.trans_lt ht2.1).ne rfl

lemma TypeThree.not_typeTwo {t : Triple p} (ht3 : TypeThree t) : ¬ TypeTwo t := by
  intro ht2
  exact (ht2.2.trans_le ht3).ne rfl

lemma TypeThree.not_typeOne {t : Triple p} (ht3 : TypeThree t) (hp : p.Prime) : ¬ TypeOne t := by
  intro ht1
  simp only [TypeOne, TypeThree] at ht1 ht3
  have hlt : t.y - t.z < 2 * t.y := by
    apply lt_of_sub_pos
    rw [sub_eq_neg_add, neg_sub', sub_neg_eq_add]
    rw [add_comm, ←add_assoc, two_mul]
    simp only [add_neg_cancel_right]
    apply lt_add_of_pos_of_lt (t.ypos hp) (t.zpos hp)
  exact ((ht1.trans_lt hlt).trans_le ht3).ne rfl

@[simps] def A1 (t : Triple p) (ht1 : TypeOne t) : Triple p where
  x := t.x + 2 * t.z
  hx := by linarith [t.hx, t.hz]
  y := t.z
  hy := t.hz
  z := t.y - t.x - t.z
  hz := by unfold TypeOne at ht1; linarith
  h_eq := by simp_rw [← t.h_eq]; ring

lemma A1_typeThree {t : Triple p} (ht1 : TypeOne t) : TypeThree (A1 t ht1) := by
  unfold TypeThree
  unfold TypeOne at ht1
  simp [A1, t.hx]

@[simps] def A2 (t : Triple p) (ht2 : TypeTwo t) : Triple p where
  x := 2 * t.y - t.x
  hx := by linarith [t.hx, t.hy, ht2.2]
  y := t.y
  hy := t.hy
  z := t.x - t.y + t.z
  hz := by linarith [ht2.1]
  h_eq := by simp_rw [← t.h_eq]; ring

lemma A2_typeTwo (hp : p.Prime) {t : Triple p} (ht2 : TypeTwo t) : TypeTwo (A2 t ht2) := by
  simp only [TypeTwo] at ht2 ⊢
  simp
  refine ⟨?_, Triple.xpos t hp⟩
  ring_nf
  linarith [Triple.zpos t hp]

@[simps] def A3 (t : Triple p) (ht3 : TypeThree t) : Triple p where
  x := t.x - 2 * t.y
  hx := by unfold TypeThree at ht3; linarith [ht3]
  y := t.x - t.y + t.z
  hy := by
    unfold TypeThree at ht3
    linarith [ht3, t.hx, t.hz]
  z := t.y
  hz := t.hy
  h_eq := by simp_rw [← t.h_eq]; ring

lemma A3_typeOne {t : Triple p} (ht3 : TypeThree t) : TypeOne (A3 t ht3) := by
  simp only [TypeOne, TypeThree, A3] at ht3 ⊢
  ring_nf
  linarith [t.hz]

/-- The actual definition of `otherInv`. Its value at `t` is `A_i t`, where `t` has type `i`. -/
noncomputable def otherInv (p : ℕ) (t : Triple p) : Triple p :=
  open Classical in
  if ht1 : TypeOne t then A1 t ht1
  else if ht2 : TypeTwo t then A2 t ht2
  else A3 t (typeThree_of_not_typeOne_typeTwo t ht1 ht2)

lemma otherInv_apply_typeOne {t : Triple p} (ht1 : TypeOne t) : otherInv p t = A1 t ht1 := by
  simp [otherInv, ht1]

lemma otherInv_apply_typeTwo {t : Triple p} (ht2 : TypeTwo t) : otherInv p t = A2 t ht2 := by
  simp [otherInv, ht2.not_typeOne, ht2]

lemma otherInv_apply_typeThree (hp : p.Prime) {t : Triple p} (ht3 : TypeThree t) :
    otherInv p t = A3 t ht3 := by
  simp [otherInv, ht3.not_typeOne hp, ht3.not_typeTwo]

lemma otherInv_inv (hp : p.Prime) : IsInvolution (otherInv p) := by
  intro t
  obtain (ht1|hnt1) := em (TypeOne t)
  · rw [otherInv_apply_typeOne ht1]
    rw [otherInv_apply_typeThree hp (A1_typeThree ht1)]
    simp [A3, A1]
    ring_nf
  obtain (ht2|hnt2) := em (TypeTwo t)
  · rw [otherInv_apply_typeTwo ht2]
    rw [otherInv_apply_typeTwo (A2_typeTwo hp ht2)]
    simp [A2]
    ring_nf
  have ht3 := typeThree_of_not_typeOne_typeTwo t hnt1 hnt2
  rw [otherInv_apply_typeThree hp ht3]
  rw [otherInv_apply_typeOne (A3_typeOne ht3)]
  simp [A1, A3]
  ring_nf

def otherInvFixedPt {k : ℕ} (hpk : p = 4 * k+1) : Triple p where
  x := 1
  hx := zero_le_one
  y := 1
  hy := zero_le_one
  z := k
  hz := by simp
  h_eq := by linarith

lemma otherInvFixedPt.typeTwo (hp : p.Prime) (hpk : p = 4 * k+1) :
    TypeTwo (otherInvFixedPt hpk) := by
  simp [TypeTwo, otherInvFixedPt]
  by_contra h0
  apply le_of_not_lt at h0
  rw [le_zero_eq] at h0
  simp [h0] at hpk
  rw [hpk] at hp
  exact Nat.not_prime_one hp

lemma otherInv_fixed_iff {k : ℕ} (hp : p.Prime) (hpk : p = 4 * k+1) (t : Triple p) :
    otherInv p t = t ↔ t = otherInvFixedPt hpk := by
  constructor
  case mpr =>
    intro heq
    have ht2 : TypeTwo t := by
      rw [heq]
      exact otherInvFixedPt.typeTwo hp hpk
    rw [otherInv_apply_typeTwo ht2]
    simp [A2, otherInvFixedPt] at heq ⊢
    subst heq
    simp
  case mp =>
    intro heq
    obtain (ht1|hnt1) := em (TypeOne t)
    · rw [otherInv_apply_typeOne ht1] at heq
      simp [A1] at heq
      exfalso
      have bad_eq : t.x + 2 * t.z = t.x := by
        conv => right; rw [←heq]; simp
      simp at bad_eq
      exact (Triple.zpos t hp).ne bad_eq.symm
    obtain (hnt2|ht2) := em' (TypeTwo t)
    · have ht3 := typeThree_of_not_typeOne_typeTwo t hnt1 hnt2
      rw [otherInv_apply_typeThree hp ht3] at heq
      simp [A3] at heq
      exfalso
      have bad_eq : t.x - 2 * t.y = t.x := by
        conv => right; rw [←heq]; simp
      simp at bad_eq
      exact (Triple.ypos t hp).ne bad_eq.symm
    rw [otherInv_apply_typeTwo ht2] at heq
    simp [A2] at heq
    have eq_xy : t.x - t.y + t.z = t.z := by
      conv => right; rw [←heq]; simp
    simp at eq_xy
    apply congr_arg (fun z => z + t.y) at eq_xy
    simp at eq_xy
    obtain (one_lt|le_one) := em' (t.x ≤ 1)
    · apply lt_of_not_le at one_lt
      exfalso
      have h_eq := t.h_eq
      rw [←eq_xy, pow_two] at h_eq
      conv at h_eq => left; right; rw [mul_assoc, mul_comm, mul_assoc]
      rw [←mul_add] at h_eq
      have one_lt_sum : 1 < t.x + t.z * 4 := by linarith [t.xpos hp, t.zpos hp]
      have zero_le_sum : 0 ≤ t.x + t.z * 4 := by linarith [one_lt_sum]
      obtain (x0|sum0) := Int.eq_one_or_eq_one_of_mul_prime t.hx zero_le_sum hp h_eq
      · exact one_lt.ne x0.symm
      exact one_lt_sum.ne sum0.symm
    have x_eq_1 : t.x = 1 := by
      linarith [le_one, t.xpos hp]
    have h_eq := t.h_eq
    simp only [←eq_xy, pow_two, mul_one, x_eq_1] at h_eq
    ext
    · -- t.x = other.x = 1
      rw [x_eq_1]
      rfl
    · -- t.y = other.y = 1
      rw [←eq_xy, x_eq_1,]
      rfl
    -- t.z = k
    change t.z = k
    zify at hpk
    rw [hpk] at h_eq
    rw [add_comm, add_left_inj] at h_eq
    have four_ne_zero : (4 : Int) ≠ 0 := by linarith
    exact Int.eq_of_mul_eq_mul_left four_ne_zero h_eq

lemma exists_fixedPoint (hp : p.Prime) (hpk : p = 4 * k + 1) (f : Triple p → Triple p)
    (hf : IsInvolution f) : ∃ t, f t = t := by
  -- otherInv has exactly 1 fixed point
  -- |ohterInv fixed| + |otherInv non-fixed| = |Triple p| = n, by Finite (Triple p)
  -- Even |otherInv non-fixed|, therefore Odd |Triple p|
  -- Even |f non-fixed|, therefore Odd |f fixed|
  -- therefore, |f fixed| ≠ 0, {f fixed} nonempty, therefore exists t
  let OI_fixed := { t | otherInv p t = t}
  have OI_fixed_eq_singleton : OI_fixed = { otherInvFixedPt hpk } := by
    apply Set.eq_of_subset_of_subset; swap
    ·  -- {otherInvFixedPt hpk} ⊆ OI_fixed
      simp only [OI_fixed, Set.singleton_subset_iff, Set.mem_setOf]
      exact (otherInv_fixed_iff hp hpk (otherInvFixedPt hpk)).mpr rfl
    simp only [OI_fixed, Set.subset_singleton_iff, Set.mem_setOf]
    intro t heq
    exact (otherInv_fixed_iff hp hpk t).mp heq
  have h_finite := Triple.prime_isFinite hp
  have OI_fixed_ncard_eq_one : OI_fixed.ncard = 1 := by
    rw [OI_fixed_eq_singleton]
    exact Set.ncard_singleton (otherInvFixedPt hpk)
  have odd_otherInv_fixed : Odd OI_fixed.ncard := by
    rw [OI_fixed_ncard_eq_one]
    exact odd_iff.mpr rfl
  have odd_card_triples : Odd (Nat.card (Triple p)) :=
    (odd_iff_ncard_fixedPoint_odd (otherInv p) (otherInv_inv hp)).mp odd_otherInv_fixed

  have odd_f_fixed : Odd {x | f x = x}.ncard := (odd_iff_ncard_fixedPoint_odd f hf).mpr odd_card_triples
  have ncard_f_fixed_nonzero : {x | f x = x}.ncard ≠ 0 := by
    intro heq
    rw [heq] at odd_f_fixed
    have zero_not_odd : ¬ Odd 0 := by exact not_odd_iff.mpr rfl
    exact zero_not_odd odd_f_fixed
  have f_fixed_nonempty : {x | f x = x}.Nonempty := by
    by_contra hyp
    rw [Set.not_nonempty_iff_eq_empty] at hyp
    rw [hyp] at ncard_f_fixed_nonzero
    apply ncard_f_fixed_nonzero
    exact Set.ncard_empty (Triple p)
  obtain ⟨t, ht⟩ := f_fixed_nonempty
  rw [Set.mem_setOf] at ht
  use t

lemma exists_sum_squares (hp : p.Prime) (hpk : p = 4 * k + 1) : ∃ (a b : ℤ), p = a^2 + b^2 := by
  -- apply exists_fixedPoint to the obvious involution, flipInv
  obtain ⟨fp, hfp⟩ := exists_fixedPoint hp hpk (flipInv p) (flipInv_involution p)
  let ffp := flipInv p fp
  have h_eq := fp.h_eq
  have ffp_x_eq_fp_x : ffp.x = fp.x := rfl
  have ffp_y_eq_fp_z : ffp.y = fp.z := rfl
  have ffp_z_eq_fp_y : ffp.z = fp.y := rfl

  have fp_y_eq_fp_z : fp.y = fp.z := by
    rw [←ffp_y_eq_fp_z]
    exact congrArg Triple.y (id hfp.symm)
  rw [←fp_y_eq_fp_z] at h_eq
  rw [mul_assoc, ←pow_two] at h_eq
  have four_eq_square_two : (4 : Int) = 2 ^ 2 := by rfl
  rw [four_eq_square_two] at h_eq
  rw [←mul_pow] at h_eq
  use fp.x, (2 * fp.y)
  exact h_eq.symm

end Triple
