import Mathlib.Tactic
import Mathlib.Order.Antichain
import CO739.Project.Ramsey

variable {α : Type*} [Preorder α] {x y z : α} {A : Set α}

open Set
section prereqs

/- A version of Ramsey's theorem. Trying to prove this would be a separate project
 that probably belongs in another file. -/
-- theorem ramseyGraph (P : ℕ → ℕ → Prop) :
--     ∃ a : ℕ → ℕ, StrictMono a ∧
--       ((∀ {i j}, i < j → P (a i) (a j)) ∨ (∀ {i j}, i < j → ¬ P (a i) (a j))) :=
--   sorry

end prereqs


/- This typeclass states that the relation `≤` is a well-quasi-order; that is: it is
  a preorder (aka quasi-order) such that every infinite sequence `a₀, a₁,...` contains
  a pair `a_i ≤ a_j` with `i < j`.
  We use Lean's `class` machinery here in the definition so that all the basic stuff
  about preorders can be pulled straight from mathlib rather than redone from scratch. -/
class IsWQO (α : Type*) [Preorder α] : Prop where
  (forall_seq_exists_le : ∀ (f : ℕ → α), ∃ i j, i < j ∧ f i ≤ f j)

/- WQOs don't have infinite descending chains -/
theorem not_exists_descending_chain (α : Type*) [Preorder α] [IsWQO α] :
    ¬ ∃ (f : ℕ → α), ∀ i j, i < j → f j < f i := by
  -- Suppose that such an `f` exists.
  rintro ⟨f, hf⟩

  -- By the definition of a WQO, there is a pair `i,j` with `i < j` and `f i < f j`
  obtain ⟨i, j, lt_i_j, f_le⟩ := IsWQO.forall_seq_exists_le f
  -- But this contradicts the choice of `f`, which states that `f j ≤ f i`.
  exact not_le_of_lt (hf i j lt_i_j) f_le


/- Antichains in a WQO are all finite. -/
theorem IsAntichain.Finite [IsWQO α] (hA : IsAntichain (· ≤ ·) A) : A.Finite := by
  -- Suppose not, so `A` is infinite
  rw [← not_infinite]
  intro h_infinite

  -- Since `A` is infinite, there is an injection `f : ℕ → A`.
  obtain ⟨f, hf⟩ := h_infinite.natEmbedding

  -- To apply `forall_seq_exists_lt`, we actually need a function from `ℕ` to `α`,
  -- so we compose `f` with the coercion from `A` to `α`
  -- Lean can 'see through' this definition, so we don't actually need to rewrite with it.
  set f' : ℕ → α := fun x ↦ (f x : α)

  -- By the definition of a `WQO`, there is a pair `i < j` with `f' i ≤ f' j`.
  obtain ⟨i, j, lt_i_j, f_le⟩ := IsWQO.forall_seq_exists_le f'

  -- Since `f i ∈ A` and `f j ∈ A`, the definition of an antichain gives that `f i = f j`.
  -- (Well, actually... it gives that `f i` and `f j` are the same when coerced to `α`.)
  have f_image_mem_A {x} : f' x ∈ A := by 
    exact Subtype.coe_prop (f x)
  have f'_eq : f' i = f' j := by
    simp only [IsAntichain, Set.Pairwise, compl_iff_not, Pi.compl_apply] at hA
    have fiA : f' i ∈ A := f_image_mem_A 
    have fjA : f' j ∈ A := f_image_mem_A
    by_contra hne 
    exact (hA fiA fjA hne) f_le
  have f_eq : f i = f j := by 
    exact SetCoe.ext f'_eq
  
  -- By the injectivity of coercion, this also means that `f i = f j`, and by the injectivity
  -- of `f`, we get that `i = j`.
  have eq_i_j := hf f_eq
  -- This contradicts `i < j`.
  exact lt_i_j.ne eq_i_j

theorem isAntichain_iff_forall_le_imp_eq {α : Type*} [Preorder α] {A : Set α} :
    IsAntichain (· ≤ ·) A ↔ ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → x ≤ y → x = y := by
  simp [IsAntichain, Set.Pairwise, ne_eq, Pi.compl_apply, compl_iff_not, not_imp_not]


-- We now show that the definition of a WQO could have been replaced with the previous two theorems.
-- Because `IsWQO` was defined as a class, the first step of the proof is a little different.
theorem WQO_of_no_infinite_antichain_or_descending_chain
    (h_desc : ¬ ∃ (f : ℕ → α), ∀ i j, i < j → f j < f i)
    (h_antichain : ∀ (A : Set α), IsAntichain (· ≤ ·) A → A.Finite) : IsWQO α := by
  refine ⟨?_⟩
  intro f
  by_contra! hcon

  have hf : f.Injective := by
    intro i j f_eq
    by_contra hne
    obtain (hlt|hlt) := lt_or_lt_iff_ne.mpr hne
    · specialize hcon i j hlt
      exact ne_of_not_le hcon f_eq
    specialize hcon j i hlt 
    exact ne_of_not_le hcon f_eq.symm

  -- Apply Ramsey's theorem
  obtain ⟨a, ha_mono, ha⟩ := ramseyGraph (fun i j ↦ f j < f i)

  obtain (h | h) := ha
  · -- use `h_desc` to find a contradiction.
    simp only [not_exists, not_forall] at h_desc
    specialize h_desc (f ∘ a)
    obtain ⟨i, j, hlt, hnlt⟩ := h_desc
    exact hnlt (h hlt)

  have hac : IsAntichain (· ≤ ·) (range (f ∘ a))
  · rw [isAntichain_iff_forall_le_imp_eq]
    -- use `simp` here.
    simp only [mem_range, Function.comp_apply, forall_exists_index, forall_apply_eq_imp_iff]
    intro i j fa_le
    obtain (hlt |hle) := lt_or_le i j
    · specialize hcon (a i) (a j) (ha_mono hlt)
      contradiction
    obtain (rfl|hlt) := eq_or_lt_of_le hle
    · rfl 
    clear hle 
    exfalso 
    specialize hcon (a j) (a i) (ha_mono hlt)
    specialize h hlt
    exact h (lt_iff_le_not_le.mpr ⟨fa_le, hcon⟩)

  -- But antichains are finite, and the range of `f ∘ a` ought to be infinite!
  -- have a look at `Set.infinite_range_of_injective`, and set things up so you can apply it.
  have range_finite : Finite (range <| f ∘ a) := h_antichain (range <| f ∘ a) hac
  have a_inj : Function.Injective a := StrictMono.injective ha_mono
  have fa_inj : Function.Injective (f ∘ a) := by 
    intro x y heq 
    apply hf at heq
    apply a_inj at heq
    assumption
  exact Set.infinite_range_of_injective fa_inj range_finite  

section product

lemma IsWQO.infinite_increasing_subsequence 
    {α : Type*} [Preorder α] [IsWQO α]
    (f : ℕ → α) :
    ∃ (a : ℕ → ℕ), StrictMono a ∧ ∀ i j, i < j → f (a i) ≤ f (a j) := by 
  obtain ⟨a, a_mono, (ha|ha)⟩ := ramseyGraph (fun i j ↦ f i ≤ f j)
  · use a 
  contrapose! ha; clear ha 
  exact IsWQO.forall_seq_exists_le (f ∘ a)

instance IsWQO.Prod {α β : Type*} [Preorder α] [Preorder β] [IsWQO α] [IsWQO β] : IsWQO (α × β) := by
  refine ⟨?_⟩
  simp_rw [Prod.le_def]
  -- you can prove this in a similar way to the previous lemma. You will need Ramsey
  intro f
  obtain ⟨a, a_mono, ha⟩ := infinite_increasing_subsequence (fun x ↦ (f x).1)
  obtain ⟨i, j, hlt, f_le⟩ := IsWQO.forall_seq_exists_le (Prod.snd ∘ f ∘ a)
  refine ⟨(a i), (a j), a_mono hlt, ha _ _ hlt, f_le⟩


lemma IsWQO.isWQO_of_mono_equiv {α β : Type*} [Preorder α] [Preorder β] (hequiv : α ≃ β) (hmono : Monotone hequiv.toFun) : IsWQO α → IsWQO β := by
  refine fun hwqo ↦ ⟨?_⟩ 
  intro f 
  obtain ⟨i, j, hlt, hyp⟩ := IsWQO.forall_seq_exists_le (hequiv.invFun ∘ f)
  use i, j, hlt 
  specialize hmono hyp 
  simp only [Equiv.invFun_as_coe, Function.comp_apply, Equiv.toFun_as_coe,
    Equiv.apply_symm_apply] at hmono 
  exact hmono 

def WQO.tuple_eqv_toFun {α : Type*} [Preorder α] {n : ℕ} : (α × (Fin n → α)) → (Fin (n + 1) → α) := by 
  intro x i
  if h : i = Fin.last n then exact x.1 
  else exact x.2 (Fin.castPred i h)

def WQO.tuple_eqv_invFun {α : Type*} [Preorder α] {n : ℕ} : (Fin (n + 1) → α ) → (α × (Fin n → α)) := by
  intro f 
  refine ⟨f (Fin.last n), f ∘ Fin.castSuccEmb⟩

def WQO.tuple_eqv {α : Type*} [Preorder α] {n : ℕ} : (α × (Fin n → α)) ≃ (Fin (n + 1) → α) where 
  toFun := tuple_eqv_toFun
  invFun := tuple_eqv_invFun 
  right_inv := by 
    intro x
    funext i 
    simp only [Fin.natCast_eq_last, tuple_eqv_toFun, tuple_eqv_invFun, 
      Function.comp_apply, Fin.castSuccEmb_apply, 
      Fin.castSucc_castPred, dite_eq_ite, 
      ite_eq_right_iff] 
    rintro rfl 
    rfl
  left_inv := by 
    intro x
    simp only [Fin.natCast_eq_last, ↓reduceDite, tuple_eqv_toFun, tuple_eqv_invFun]
    ext 
    · rfl 
    rename Fin n => i
    simp only [tuple_eqv_toFun, tuple_eqv_invFun,
      Function.comp_apply, Fin.castSuccEmb_apply, Fin.castPred_castSucc, 
      dite_eq_ite, ite_eq_right_iff]
    intro h
    exfalso 
    have hne : i.val ≠ n := by 
      exact i.2.ne
    apply congr_arg Fin.val at h
    exact hne h

lemma WQO.tuple_eqv_mono {α : Type*} [Preorder α] {n : ℕ} : Monotone (tuple_eqv_toFun (α := α) (n := n)) := by 
  intro x y hle i
  rw [Prod.le_def] at hle 
  if h : i = Fin.last n then 
    simp only [h, ↓reduceDite, tuple_eqv_toFun]
    exact hle.1
  else 
    simp only [h, ↓reduceDite, tuple_eqv_toFun]
    replace hle := hle.2 (i.castPred (of_eq_false (eq_false h)))
    exact hle 

/- *BONUS*
`n`-tuples of elements in a well-quasi-order form a well-quasi-order.
This is mathematically just an induction using the previous fact, but setting it up correctly
is likely a challenge. -/
instance WQO.tuple {α : Type*} [Preorder α] [IsWQO α] : IsWQO (Fin n → α) := by
  induction n 
  case zero => 
    refine ⟨fun f ↦ ?_⟩
    refine ⟨0, 1, ?_, ?_⟩ 
    · linarith 
    simp only [le_of_subsingleton]
  case succ n ih => 
    refine IsWQO.isWQO_of_mono_equiv tuple_eqv tuple_eqv_mono ?_ 
    rename IsWQO α => α_wqo 
    refine @IsWQO.Prod _ _ _ _ α_wqo ih

end product
