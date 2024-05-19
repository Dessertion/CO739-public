/-
# The Well-Ordering Principle

This file proves the well-ordering principle from Zorn's lemma - the argument is outlined in
exercise 8.5.19 of Tao's 'Analysis 1'. This is intended to be done *after* `Zorn.lean`.

Just like the 'Zorn' exercise, we set up the proof in a way that makes limited use of mathlib.
We avoid the mathlib API for well-ordered sets, working with the definitions ourselves.
-/

import CO739.Exercises.Zorn

open Set

section WellOrder

/-
The proof shows that each set `X` is well-ordered as follows:

(0) Consider the family `Ω` of pairs `(Y, ≤)` where `Y ⊆ X` and `≤` is well-order of `Y`.
(1) Prove that the 'initial segment or equal' ordering `≼` on `Ω` is a partial order.
(2) Prove that every chain in `Ω` has an upper bound with respect to `≼`.
(3) By Zorn's lemma, conclude that there is a maximal element of `Ω`.
(4) Every maximal element `(Y, ≤)` of `Ω` must have `Y = X`, and therefore give a well-order of `X`.

We formalize this, we take the following approach:

(0) In informal mathematics, this is the easy part! In formalization, this is a design question,
    so needs some real thought.

    In the proof `Ω` is going to be a family on which we will define a global ordering and apply
    Zorn. So ideally, we want to define `Ω` as an object in a framework compatible with our
    statement of Zorn. Typing `#check zorn` gives the following:

    `zorn.{u_1} {α : Type u_1} [Nonempty α] [PartialOrder α]`
      `(h : ∀ (C : Set α), IsChain C → ∃ b, IsUB C b) : ∃ m, IsMaximal m`

    So Zorn applies to some `α : Type*` in which `≤` is defined via a `PartialOrder α`.
    The idiomatic thing, therefore, is to define a type `α` encoding the elements of `X`, and
    then another type `WOSet α` corresponding to `Ω`.

    The elements of `WOSet α` are themselves orderings. These have a different flavour
    from the global ordering; we will be doing things like looking at a pair of elements `x,y`,
    and asking if they are comparable in one well-ordered set versus another.
    It is possible to do this with instances on subtypes, but I want to hold off on this
    kind of dependent-type-theory-heavy approach for now.

    So we actually define `WOSet α` as a custom structure consisting of a set `S`,
    an order relation `le`, and a collection of rules together stating that `le` is only defined on
    pairs in `S`, and forms a well-order of `S`. Because this is a bespoke structure, this
    means we can't hook into all the mathlib API for the `≤` notation, but the advantage is
    that we can make it do exactly what we want, and avoid the headache of a family of relations
    with different domains. We also get some practice in building API for simple structures.

    Before we talk about the rest of the proof, let's define a `WOSet α`.
-/

/-- A structure consisting of a set `S` in `α`, together with a well-ordering `le : α → α → Prop`.
*To keep you on your toes, I've included exactly two mistakes in the definition of this structure.*
Read the whole thing, find them and fix them. -/
@[ext] structure WOSet (α : Type*) where
  -- the underlying set `S`. A more idiomatic/advanced approach would call this set
  -- `carrier` and use coercions to identify a `W : WOSet α` with its underlying set,
  -- but we keep things more elementary for now. If `W` is a `WOSet α`,
  -- then `W.S` is the way to refer to the underlying set of `W` being ordered.
  (S : Set α)

  -- The well-ordering of the underlying set. So if `W : WOSet α`, then `W.le a b` should
  -- be thought of as meaning that '`a ≤ b` in the ordering `≤` given by `W`.'
  (le : α → α → Prop)

  -- this is the axiom that `le a b` only applies to pairs `a,b ∈ S`.
  (supportedOn : ∀ a b, le a b → a ∈ S ∧ b ∈ S)

  -- the ordering `le` is reflexive, transitive and antisymmetric.
  (refl : ∀ a ∈ S, le a a)
  (antisymm : ∀ a b, le a b → le b a → a = b)
  (trans : ∀ a b c, le a b → le b c → le a c)

  -- Every nonempty subset of `S` contains a minimum element with respect to `le`.
  (exists_min : ∀ T ⊆ S, T.Nonempty → ∃ b ∈ T, ∀ t ∈ T, le b t)


-- `α` is a type in which `x,y,z` are elements, `S` is a set, and `W,W'` are `WOSet`s.
variable {α : Type*} {x y z : α} {S : Set α} {W W' : WOSet α}

section WOSet

/- Let's define an example of this structure in the easiest case possible;
we should trivially be able to define a well-ordering of the empty set.

To define a term `W : WOSet α`, we need to fill in all the structure fields.
There are quite a few of these fields, but you don't have to copy them all out; if you type
`def WOSet.empty (α : Type*) : WOSet α := _`,
then click on the blue lightbulb that comes up, the lean extension can automatically
build you a skeleton where all the structure fields are written for you. -/
def WOSet.empty (α : Type*) : WOSet α where
  -- the underlying set is the empty set `∅`.
  S := ∅
  -- the ordering is the relation which ignores its two arguments and says 'no'.
  le := fun _ _ ↦ False

  -- it isn't rocket science to show that this choice of `S` and `le` satisfies all the rules.
  -- `simp` can do most of the work; it knows, for example, that the empty set has no elements.
  supportedOn := by simp
  refl := by simp
  antisymm := by simp
  trans := by simp
  exists_min := by
    -- unfortunately, `simp` isn't smart enough for this one.
    -- You need to tell it what the subsets of the empty set are.
    simp [subset_empty_iff]

-- By default, `W` and `W'` refer to well-ordered sets.
variable {W W' : WOSet α}

/-- If `h : W.le x y`, then we want to be able to quickly produce the proofs that
`x ∈ W.S` and `y ∈ W.S`. The following two lemmas let us do this by writing `h.mem_left`
and `h.mem_right` rather than using `W.supportedOn` with underscores. -/
theorem WOSet.le.mem_left (h : W.le x y) : x ∈ W.S :=
  (W.supportedOn x y h).1

theorem WOSet.le.mem_right (h : W.le x y) : y ∈ W.S :=
  (W.supportedOn x y h).2

/-- This lets us write `h.trans h'` instead of `W.trans _ _ _ h h'`. -/
theorem WOSet.le.trans {W : WOSet α} (h : W.le x y) (h' : W.le y z) : W.le x z :=
  W.trans _ _ _ h h'

/-- This lets us write `h.antiysmm h'` instead of `W.antisymm _ _ h h'`. -/
theorem WOSet.le.antisymm (h : W.le x y) (h' : W.le y x) : x = y :=
  W.antisymm _ _ h h'

/-- The 'less-than' relation induced by a well-ordered set. `W.lt x y` means `W.le x y` and `x ≠ y`.
The lemmas ahead are isomorphic to existing stuff for `≤` and `<` in mathlib,
but it is a good exercise to figure out the proofs yourself, if only once.
Try to use the dot notation we just enabled where possible, rather than
the structure fields of `WOSet` directly. Underscores can get old. -/
def WOSet.lt (W : WOSet α) (x y : α) := W.le x y ∧ x ≠ y

/-- If `h : W.lt x y`, we want to be able to easily say that `W.le x y` and that `x ≠ y`.
We could use `h.1` and `h.2` for this, but it is more readable to allow `h.le` and `h.ne` instead.
These next two lemmas enable this.-/
theorem WOSet.lt.le (h : W.lt x y) : W.le x y :=
  h.1

theorem WOSet.lt.ne (h : W.lt x y) : x ≠ y :=
  h.2

theorem WOSet.lt.trans_le (h : W.lt x y) (h' : W.le y z) : W.lt x z := by
  constructor
  · exact h.le.trans h'
  rintro rfl
  apply h.ne
  exact h.le.antisymm h'

theorem WOSet.le.trans_lt (h : W.le x y) (h' : W.lt y z) : W.lt x z := by
  refine ⟨h.trans h'.le, ?_⟩
  rintro rfl
  exact h'.ne <| h'.le.antisymm h

theorem WOSet.lt.trans (h : W.lt x y) (h' : W.lt y z) : W.lt x z :=
  /- the proof can be a term that is this long:
  ________________ -/
  h.trans_le h'.le

theorem WOSet.le_or_lt (hx : x ∈ W.S) (hy : y ∈ W.S) : W.le x y ∨ W.lt y x := by
  -- prove this by applying `W.exists_min` to the set `{x,y}`.
  let xy : Set α := {x,y}
  have xy_subset : xy ⊆ W.S := by
    intro a a_mem
    cases a_mem <;> (rename _ => h ; try simp at h ; subst h ; assumption)


  have xy_nonempty : xy.Nonempty := by tauto
  have hyp := W.exists_min {x,y} xy_subset xy_nonempty
  obtain ⟨a, a_mem, hyp⟩ := hyp
  cases a_mem <;> (rename _ => h ; try simp at h ; symm at h ; subst h)
  case inl => left; apply hyp y; simp
  case inr =>
    obtain (heq | hne) := eq_or_ne x y
    case inl => left; subst heq; exact W.refl _ hx
    case inr =>
      right; refine ⟨?_, hne.symm⟩
      apply hyp; solve | simp

theorem WOSet.le.not_lt (h : W.le x y) : ¬ W.lt y x := by
  -- this `intro` line is nice. To prove a negation, we `intro` it. But `W.lt y x` is definitionally
  -- `(W.le y x) ∧ y ≠ x`, and we can deconstruct and introduce it at the same time.
  -- (If this is vertigo-inducing, `intro hlt` + `obtain ⟨hle,hne⟩ := hlt` does this same thing.)
  intro ⟨hle, hne⟩
  apply hne
  exact hle.antisymm h

theorem WOSet.lt.not_le (h : W.lt x y) : ¬ W.le y x := by
  intro hle
  exact hle.not_lt h

theorem WOSet.le_iff_not_lt {W : WOSet α} (hx : x ∈ W.S) (hy : y ∈ W.S) :
    W.le x y ↔ ¬ W.lt y x := by
  -- a slightly different approach to an `iff` proof here.
  obtain (h | h) := WOSet.le_or_lt hx hy
  · apply iff_of_true
    · assumption
    exact h.not_lt
  apply iff_of_false
  · exact h.not_le
  simp; assumption

theorem WOSet.lt_iff_not_le {W : WOSet α} (hx : x ∈ W.S) (hy : y ∈ W.S) :
    W.lt x y ↔ ¬ W.le y x := by
  rw [le_iff_not_lt hy hx, not_not]

/-- A cute way to prove two `WOSet`s are equal. -/
theorem WOSet.eq_iff : W = W' ↔ W.S ⊆ W'.S ∧ ∀ x y, W'.le x y → W.le x y := by
  constructor
  · rintro rfl
    simp [Subset.rfl]
  intro ⟨hss, h⟩
  -- Since we tagged the definition `WOSet` with `ext`, we can use the `ext` tactic
  -- to prove two `WOSets` are equal.
  ext x y
  · constructor
    case mp => intro x_mem; exact mem_of_mem_of_subset x_mem hss
    case mpr =>
      intro x_mem
      specialize h x x (W'.refl _ x_mem)
      exact h.mem_left
  refine ⟨?mp, ?mpr⟩ <;> intro hle
  case mp =>
    by_contra hnle
    obtain ⟨x_mem_S,y_mem_S⟩ := W.supportedOn _ _ hle
    have x_mem_S' : x ∈ W'.S := mem_of_mem_of_subset x_mem_S hss
    have y_mem_S' : y ∈ W'.S := mem_of_mem_of_subset y_mem_S hss
    rw [←(lt_iff_not_le y_mem_S' x_mem_S')] at hnle
    have hle' : W.le y x := h _ _ hnle.1
    exact hnle.2 (hle'.antisymm hle)
  case mpr =>
    apply h; assumption

end WOSet



/-
Now we move onto (1) in our sketch:

(1) Prove that the 'initial segment or equal' ordering `≼` on `Ω` is a partial order.

Instead of `Ω`, we now have `WOSet α`. So we want to define a relation
`IsInitialSegment W W'` for `W W' : WOSet α`, and prove that
the relation `W = W' ∨ IsInitialSegment W W'` is transitive,
reflexive and antisymmetric.

This follows from the fact that `IsInitialSegment` is transitive and irreflexive.
The mathematically least trivial part is the transitivity; The rest is just plumbing.
It will give us some more practice building API, though!

 -/

section Segment

/-- The definition of an initial segment. This differs in appearance from Tao's definition
in two ways. First, he has `W.le x y ↔ W'.le x y` rather than a one-way implication.
Second, Tao has `W.S = {y ∈ W'.S | W'.lt y x}`. In fact, the `y ∈ W'.S` is redundant for us,
because `W'.lt y x` implies it. The fact that we only need `→` for the first part is less
obvious, but we will prove it in a minute with `IsInitialSegment.le_iff_le`.

In general, a weak definition is good! It makes it easier to prove things satisfy the definition,
and the stronger consequences can be written as lemmas. -/
def IsInitialSegment (W W' : WOSet α) :=
  (∀ x y, W.le x y → W'.le x y) ∧ (∃ x ∈ W'.S, W.S = {y | W'.lt y x})

theorem IsInitialSegment.le_of_le (h : IsInitialSegment W W') (hxy : W.le x y) : W'.le x y :=
  h.1 _ _ hxy

theorem IsInitialSegment.eq_setOf_lt (h : IsInitialSegment W W') :
    ∃ x ∈ W'.S, W.S = {y | W'.lt y x} := h.2

theorem IsInitialSegment.le_iff_le (h : IsInitialSegment W W') (hy : y ∈ W.S) :
    W.le x y ↔ W'.le x y := by
  -- this takes a bit of thought. You'll need to use `h.eq_setOf_lt`.
  constructor <;> intro hle
  case mp =>
    -- W.le x y → W'.le x y
    exact h.le_of_le hle
  case mpr =>
    -- W'.le x y → W.le x y
    obtain ⟨h', h⟩ := h
    obtain ⟨m, mW', W_def⟩ := h
    have xW' : x ∈ W'.S := hle.mem_left
    have yW' : y ∈ W'.S := hle.mem_right
    have y_lt_m : W'.lt y m := by
      rw [W_def, mem_setOf] at hy
      exact hy
    have xW : x ∈ W.S := by
      by_contra hyp
      have m_le_x : ¬ W'.lt x m := by
        intro
        apply hyp
        change x ∈ W.S
        simp [W_def]; assumption
      rw [←(WOSet.le_iff_not_lt mW' xW')] at m_le_x
      have y_lt_x : W'.lt y x := y_lt_m.trans_le m_le_x
      exact y_lt_x.not_le hle
    by_contra hyp
    rw [←WOSet.lt_iff_not_le hy xW] at hyp
    have y_lt'_x : W'.lt y x := ⟨h' _ _ hyp.1, hyp.2⟩
    exact hle.not_lt y_lt'_x

theorem IsInitialSegment.lt_iff_lt (h : IsInitialSegment W W') (hy : y ∈ W.S) :
    W.lt x y ↔ W'.lt x y := by
  -- this is easier - use the definition of `WOSet.lt` and the previous lemma.
  constructor <;> intro hlt
  case mp  => exact ⟨(le_iff_le h hy).1 hlt.1, hlt.2⟩
  case mpr => exact ⟨(le_iff_le h hy).2 hlt.1, hlt.2⟩

theorem IsInitialSegment.lt_of_lt (h : IsInitialSegment W W') (hxy : W.lt x y) : W'.lt x y := by
  rwa [← h.lt_iff_lt hxy.le.mem_right]

theorem IsInitialSegment.subset (h : IsInitialSegment W W') : W.S ⊆ W'.S := by
  intro x xW
  have le'_x_x : W'.le x x := h.le_of_le (WOSet.refl _ x xW)
  exact le'_x_x.mem_left

theorem IsInitialSegment.ssubset (h : IsInitialSegment W W') : W.S ⊂ W'.S := by
  rw [ssubset_iff_of_subset h.subset]
  by_contra hyp; simp at hyp
  obtain ⟨_, m, mW', W_def⟩ := h
  have mW : m ∈ W.S := hyp m mW'
  have lt'_m_m : W'.lt m m := by
    rw [W_def, mem_setOf] at mW; assumption
  exact lt'_m_m.2 rfl

theorem IsInitialSegment.irrefl (W : WOSet α) : ¬ IsInitialSegment W W := by
  intro h
  exact h.ssubset.ne rfl

theorem IsInitialSegment.trans {W₁ W₂ W₃ : WOSet α} (h : IsInitialSegment W₁ W₂)
    (h' : IsInitialSegment W₂ W₃) : IsInitialSegment W₁ W₃ := by
  obtain ⟨x₂, x₂W₂, W₁_def⟩ := h.eq_setOf_lt
  constructor
  · intro x y le
    apply h'.le_of_le
    apply h.le_of_le
    assumption
  have x₂W₃ : x₂ ∈ W₃.S := by
    apply WOSet.le.mem_left (y := x₂)
    apply h'.le_of_le
    apply W₂.refl _ x₂W₂
  refine ⟨x₂, x₂W₃, ?_⟩
  rw [W₁_def]
  apply eq_of_subset_of_subset

  · -- trivial case, ∈ W₂ → ∈ W₃
    simp; intro y
    apply h'.lt_of_lt
  simp; intro y y_lt
  exact (h'.lt_iff_lt x₂W₂).2 y_lt

lemma IsInitialSegment.forall_lt_of_mem_diff {W W' : WOSet α} (h : IsInitialSegment W W') {x : α} (hx : x ∈ W'.S \ W.S)
  : ∀ y ∈ W.S, W'.lt y x := by
  obtain ⟨k, kW', W_def⟩ := h.eq_setOf_lt
  intro y yW
  simp at hx;
  obtain ⟨xW', not_xW⟩ := hx
  obtain (h|h) := W'.le_or_lt kW' xW'
  · simp [W_def] at yW
    apply yW.trans_le h
  exfalso
  simp [W_def] at not_xW
  contradiction

/-- This shows that the 'initial segment or equal' relation is a partial order, which
  allows us to use `≤` and all the nice API that comes with it. -/
instance (α : Type*) : PartialOrder (WOSet α) where
  le W W' := W = W' ∨ IsInitialSegment W W'
  le_refl W := Or.inl rfl
  le_trans := by
    -- when you are introducing a hypothesis of the form `a = b`, you can use `rintro` with `rfl`
    -- to automatically do the substitutions without having to `rw`.
    -- the line below does this with two hypotheses at once, splitting into four cases.
    rintro W₁ W₂ W₃ (rfl | h) (rfl | h')
    · left; rfl
    · right; assumption
    · right; assumption
    right; exact h.trans h'
  le_antisymm := by
    rintro W W' (rfl | h)
    · simp
    rintro (rfl | h')
    · rfl
    simp [WOSet.eq_iff]
    exact ⟨h.subset, λ _ _ => h'.le_of_le⟩

/-
Now we are done with (1). But let's write some more lemmas so it is easy to interact with
`≤` and `<`.
-/

/-- This one is true by definition. -/
theorem WOSet.le_iff_eq_or_initialSegment : W ≤ W' ↔ W = W' ∨ IsInitialSegment W W' := Iff.rfl

theorem WOSet.lt_iff_initialSegment : W < W' ↔ IsInitialSegment W W' := by
  rw [lt_iff_le_and_ne, WOSet.le_iff_eq_or_initialSegment, Ne, or_and_right]
  simp only [and_not_self, false_or, and_iff_left_iff_imp]
  rintro h rfl
  exact h.irrefl W

theorem WOSet.subset_of_le (h : W ≤ W') : W.S ⊆ W'.S := by
  obtain (rfl | hlt) := h
  · rfl
  exact hlt.subset


/-- An alternative way to show that `W ≤ W'`. -/
theorem WOSet.le_alt (h : ∀ x y, W.le x y → W'.le x y)
    (h_seg : ∀ x y, W'.le x y → y ∈ W.S → x ∈ W.S) : W ≤ W' := by

  have hss : W.S ⊆ W'.S := by
    intro x hx
    exact (h _ _ (W.refl _ hx)).mem_left

  have h_or := eq_empty_or_nonempty (W'.S \ W.S)
  rw [diff_eq_empty] at h_or
  obtain (hss' | hne) := h_or
  · -- In this case, use `WOSet.eq_iff` to show that `W = W'`. Almost all the work is done.
    left
    simp [WOSet.eq_iff]
    refine ⟨hss, ?_⟩
    intro x y le'_x_y
    have xW' := le'_x_y.mem_left
    have yW' := le'_x_y.mem_right
    have xW := hss' xW'
    have yW := hss' yW'

    by_contra con_hyp
    rw [←WOSet.lt_iff_not_le yW xW] at con_hyp
    apply con_hyp.2
    exact (h _ _ con_hyp.1).antisymm le'_x_y
  -- Now show that `W` is an initial segment of `W'`.
  right
  constructor
  · exact h
  -- Show that the minimum `x` of `W'.S \ W.S` works.
  have hmin := by
    refine W'.exists_min (W'.S \ W.S) (diff_subset _ _) ?_
    assumption

  simp only [mem_diff, and_imp] at hmin
  obtain ⟨x, ⟨hxW', hxW⟩, hx⟩ := hmin
  refine ⟨x, hxW', ?_⟩
  apply eq_of_subset_of_subset
  · intro y yW
    simp
    have yW' := hss yW
    by_contra hyp
    rw [←WOSet.le_iff_not_lt hxW' yW'] at hyp
    apply hxW
    exact h_seg x y hyp yW
  intro y y_mem
  simp at y_mem
  have yW' := y_mem.1.mem_left
  by_contra not_yW
  have le'_x_y := hx y yW' not_yW
  exact y_mem.2 (y_mem.1.antisymm le'_x_y)

/-- This gives us the fact that `WOSet α` isn't the empty type.
(If you have removed the `Nonempty α` assumption from our proof of Zorn, you won't need this) -/
instance {α : Type*} : Nonempty (WOSet α) :=
  ⟨WOSet.empty α⟩

end Segment


/- We now skip to the first part of
(4) : Every maximal element `(Y, ≤)` of `Ω` must have `Y = X`

(We do this now because it's a bit easier than working with chains)

The idea here is simple enough; if we had a maximal well-ordered set that wasn't all of `X`,
we could add some element to it to get a larger well-ordered set, by just declaring it to be
the new maximum of the order.

To formalize this, we define a function `WOSEt.insertAbove`, which takes a nonelement `a`
of some `W : WOSet α` for which `ha : a ∉ W.S`, and glues `a` to the top of `W`.
Then we need to show that this gives a larger set wrt `≤`; i.e that `W < W.insertAbove a ha`.
That's what this next section does. -/

section Insert

/-- Given a nonelement of a `WOSet`, we can add it above everything in the set to get
a larger `WOSet`. Of course we actually need to say what the new well-ordering is, and prove
that it's a well-ordering.
This kind of thing tends to be a bit tedious, because it's so obvious intuitively
and involves a lot of case splitting. I've completed most of it. -/
def WOSet.insertAbove (W : WOSet α) (a : α) (ha : a ∉ W.S) : WOSet α where
  S := insert a W.S
  le x y := W.le x y ∨ (x ∈ insert a W.S ∧ y = a)
  supportedOn := by
    simp only [mem_insert_iff]
    rintro x y (hr | hr)
    · -- we know `x, y ∈ W.S`, so just tell this to the simplifier rather than `constructor` etc.
      simp [hr.mem_left, hr.mem_right]

    -- `hr` can be deconstructed further here. Note that we can use `rfl` in the
    -- `obtain` to just identify `y` and `a` everywhere rather than using rewrites.
    obtain ⟨(rfl | hx), rfl⟩ := hr
    · simp
    simp [hx]
  refl := by
    -- `simp?` does quite a lot here.
    simp only [mem_insert_iff, forall_eq_or_imp, true_or, and_self, or_true, true_and]
    intro x hx
    left
    exact W.refl x hx
  antisymm := by
    simp only [mem_insert_iff]
    -- this `rintro` splits into four cases with one command.
    -- We in fact could take this further; try writing
    -- `rintro x y (hxy | ⟨(rfl | hy), rfl⟩) (hyx | ⟨(hy | hy), hxy⟩)` instead of the line below.
    rintro x y (hxy | hxy) (hyx | hyx)
    · exact W.antisymm _ _ hxy hyx
    · obtain ⟨(rfl | -), rfl⟩ := hyx
      · rfl
      have := hxy.mem_left; contradiction
    obtain ⟨(rfl | -), rfl⟩ := hxy
    · rfl
    · have := hyx.mem_left
      contradiction
    rw [hxy.2, hyx.2]
  trans := by
    simp only [mem_insert_iff]
    rintro x y z (hxy | hxy) (hyz | hyz)
    · left; exact hxy.trans hyz
    · right; exact ⟨Or.inr hxy.mem_left, hyz.2⟩
    · obtain ⟨hxy, rfl⟩ := hxy
      exfalso
      exact ha hyz.mem_left
    · right; refine ⟨hxy.1, hyz.2⟩
  exists_min := by
    intro T hT hTne
    by_cases hTa : T = {a}
    · simp [hTa]
    -- Invoke `W.exists_min` with the set `T \ {a}`.
  -- (So we need that it is a nonempty subset of `W.S`)
    have hss : T \ {a} ⊆ W.S := by
      have h' := diff_subset_diff_left hT (t := {a})
      refine subset_trans h' ?_
      simp

    have hne : (T \ {a}).Nonempty := by
      by_contra hyp
      rw [not_nonempty_iff_eq_empty] at hyp
      rw [diff_eq_empty] at hyp
      rw [Nonempty.subset_singleton_iff hTne] at hyp
      exact hTa hyp

    have hmin := W.exists_min (T \ {a}) hss hne
    obtain ⟨b, hb⟩ := hmin
    have hbS : b ∈ W.S := mem_of_mem_of_subset hb.1 hss
    simp only [mem_diff, mem_singleton_iff, and_imp] at hb
    use b
    simp only [mem_insert_iff, hbS, or_true, true_and, hb.1]
    intro t ht
    rw [or_iff_not_imp_right]
    exact hb.2 t ht

theorem WOSet.lt_insertAbove (W : WOSet α) (a : α) (ha : a ∉ W.S) : W < W.insertAbove a ha := by
  simp only [insertAbove, mem_insert_iff, lt_iff_initialSegment, IsInitialSegment, WOSet.lt,
    ne_eq, exists_eq_or_imp, and_true]
  constructor
  · tauto
  -- do we want `left` or `right` here?
  left
  apply eq_of_subset_of_subset
  · intro x xW
    simp
    have x_not_a : ¬ x = a := by
      rintro rfl
      exact ha xW
    refine ⟨?_, x_not_a⟩
    right; right; exact xW
  intro x; simp
  rintro (h|h|h) x_not_a
  · exfalso
    exact ha h.mem_right
  · exfalso
    exact x_not_a h
  assumption

/-- Because of the previous lemma, every maximal well-ordered set must contain everything. -/
theorem eq_univ_of_maximal (W : WOSet α) (hW : IsMaximal W) : W.S = univ := by
  by_contra! h
  rw [ne_univ_iff_exists_not_mem] at h

  unfold IsMaximal at hW
  obtain ⟨a, not_aW⟩ := h
  let V := W.insertAbove a not_aW
  have lt_W_V := W.lt_insertAbove a not_aW
  have le_W_V : W ≤ V := le_of_lt lt_W_V
  specialize hW V le_W_V
  exact ne_of_lt lt_W_V hW

end Insert

/-
Now we have to move onto ...

(2) Prove that every chain in `Ω` has an upper bound with respect to `≼`.

That is, we have some `C : Set (WOSet α)` (i.e. a `Set` of `WOSet α`s) for which `IsChain C`.
The upper bound of the chain as a mathematical object should be easy to see;
we define the `U : WOSet α` for which `U.S` the union of `W.S` for all `W ∈ Ws`,
and define a well-ordering on `U` by using the well-orderings on the chain,
which are all consistent with each other by the definition of `≤`.
There is a bit of work here to do, though. What is the actual ordering on `U`?

There are multiple ways to define it; the easiest is probably to say that
`U.le x y` if and only if `W.le x y` for some `W ∈ Ws`.

So now we have to prove that that choice of `le` gives a well-ordering on the union of
all the `W ∈ Ws`. Then we have to prove that the well-ordering defined on the union
is an upper bound for the chain. This is all work, so let's start on it.
-/

section Chain

-- Define a new variable; by default `Ws` means a set of `WOSet`s.
variable {Ws : Set (WOSet α)}

/-- A chain is a set where any two elements are comparable. For our particular partial ordering,
this means that for any `W,W'` in the chain, either they are equal or one is an initial segment
of another. We use this a few times; this lemma streamlines it. -/
theorem IsChain.eq_or_segment_or_segment (hWs : IsChain Ws) (hW : W ∈ Ws) (hW' : W' ∈ Ws) :
    W = W' ∨ IsInitialSegment W W' ∨ IsInitialSegment W' W := by
  obtain (h|h) := hWs.le_or_lt_of_mem_of_mem hW hW'
  case inr =>
    right; right
    rwa [←WOSet.lt_iff_initialSegment]
  case inl =>
    cases eq_or_lt_of_le h with
    | inl h => left; assumption
    | inr h => right; left; rwa [←WOSet.lt_iff_initialSegment]
  -- rwa [WOSet.le_iff_eq_or_initialSegment, WOSet.lt_iff_initialSegment, or_assoc] at h

/-- We want to be able to conclude that `W'.le x y` from `W.le x y` for `W,W'` in the chain.
This can be proved just knowing that `y ∈ W'.S`.
(I think) we only use this once, but the proof flows better if we abstract it out. -/
theorem IsChain.le_of_le (hWs : IsChain Ws) (hW : W ∈ Ws) (hW' : W' ∈ Ws) (hxy : W.le x y)
    (hy : y ∈ W'.S) : W'.le x y := by
  obtain (rfl | hseg | hseg) := hWs.eq_or_segment_or_segment hW hW'
  · exact hxy
  · exact hseg.le_of_le hxy
  rwa [hseg.le_iff_le hy]

/-- We can do something similar for `W.lt`. Use copy-paste to prove this. -/
theorem IsChain.lt_of_lt (hWs : IsChain Ws) (hW : W ∈ Ws) (hW' : W' ∈ Ws) (hxy : W.lt x y)
    (hy : y ∈ W'.S) : W'.lt x y := by
  obtain (rfl | hseg | hseg) := hWs.eq_or_segment_or_segment hW hW'
  · exact hxy
  · exact hseg.lt_of_lt hxy
  rwa [hseg.lt_iff_lt hy]

/-- The `WOSet` union of a chain. -/
def unionChain (Ws : Set (WOSet α)) (hWs : IsChain Ws) : WOSet α where
  -- the syntax for the union is a bit complicated here, since it involves subtypes.
  -- luckily, it's basically made invisible by just typing `simp?` at the beginning of
  -- all the proofs, which transforms the goal into something concrete not using unions.
  S := ⋃ (W : Ws), (W : WOSet α).S

  -- to avoid the awkwardness of saying 'choose some W ∈ Ws containing x and y',
  -- we define the `le` relation on the union in terms of existence.
  le x y := ∃ W ∈ Ws, W.le x y

  supportedOn := by
    simp only [iUnion_coe_set, mem_iUnion, exists_prop, forall_exists_index, and_imp]
    intro x y W hW hxy
    constructor
    · exact ⟨W, hW, hxy.mem_left⟩
    · exact ⟨W, hW, hxy.mem_right⟩

  refl := by
    simp only [iUnion_coe_set, mem_iUnion, exists_prop, forall_exists_index, and_imp]
    intro a W hW ha
    exact ⟨W, hW, W.refl _ ha⟩

  antisymm := by
    simp only [forall_exists_index, and_imp]
    intro x y W hW hxy W' hW' hyx
   -- split into cases using `hWs.eq_or_segment_or_segment`:
    -- either `W = W`, or one is a segment of another.
    have h_cases := hWs.eq_or_segment_or_segment hW hW'
    obtain (rfl | hseg | hseg) := h_cases
    · exact hxy.antisymm hyx
    · exact (hseg.le_of_le hxy).antisymm hyx
    exact hxy.antisymm (hseg.le_of_le hyx)

  trans := by
    simp only [forall_exists_index, and_imp]
    intro x y z W hW hxy W' hW' hyz
    -- split into cases like earlier
    obtain (rfl|h|h) := hWs.eq_or_segment_or_segment hW hW'
    · refine ⟨W, hW', hxy.trans hyz⟩
    · refine ⟨W', hW', ?_⟩
      have le'_x_y : W'.le x y := h.le_of_le hxy
      exact le'_x_y.trans hyz
    refine ⟨W, hW, ?_⟩
    have le_y_z : W.le y z := h.le_of_le hyz
    exact hxy.trans le_y_z

  exists_min := by
    simp only [iUnion_coe_set]
    intro T hT hTne

    have hW : ∃ W ∈ Ws, (W.S ∩ T).Nonempty := by
      by_contra! hcon
      obtain ⟨x, hxT⟩ := hTne
      -- use `hxT` to show find some `W ∈ Ws` for which `W.S ∩ T` contains `x`.
      -- then contradict `hcon`.

      -- this is such an awful way, but hey it works!
      let U := ⋃ i ∈ Ws, i.S
      let U' := { WOSet.S i | i ∈ Ws }.sUnion
      have U_eq_U' : U' = U := by
        apply eq_of_subset_of_subset <;> (intro s; simp [U, U'])
      change T ⊆ U at hT
      rw [←U_eq_U'] at hT
      have is_x : ∃ z ∈ U', x = z := by
        refine ⟨x, hT hxT, rfl⟩
      rw [exists_sUnion] at is_x
      obtain ⟨S, hS, x', xS, rfl⟩ := is_x
      simp at hS
      obtain ⟨W, WWs, rfl⟩ := hS
      specialize hcon W WWs
      rw [←not_nonempty_iff_eq_empty] at hcon
      apply hcon
      use x; simp; exact ⟨xS, hxT⟩
    obtain ⟨W, hW, hWT⟩ := hW

    -- use `h_min` to find a minimum `b` of `W.S ∩ T`.
    have h_min := W.exists_min (W.S ∩ T) (inter_subset_left _ _) hWT
    simp only [mem_inter_iff, and_imp] at h_min

    obtain ⟨b, ⟨hbW, hbT⟩, hbmin⟩ := h_min


    -- show that this `b` is actually a minimum of everything
    use b, hbT
    intro t ht
    have htC := mem_of_mem_of_subset ht hT
    simp only [mem_iUnion, exists_prop] at htC
    obtain ⟨W', hW', htW'⟩ := htC

    -- if `t ∈ W.S`, we can just use `W` and `hbmin`.
    by_cases htW : t ∈ W.S
    · refine ⟨W, hW, ?_⟩
      apply hbmin t htW ht

    -- Since `t ∈ W'.S \ W.S` but `W` and `W'` are in a chain,
    -- we know `W` is an initial segment of `W'`.
    have hseg : IsInitialSegment W W' := by

      obtain (h|h) := hWs.le_or_lt_of_mem_of_mem hW hW'
      · obtain (rfl|h) := eq_or_lt_of_le h
        · exfalso; exact htW htW'
        · rwa [←WOSet.lt_iff_initialSegment]
      exfalso
      rw [WOSet.lt_iff_initialSegment] at h
      have le'_t_t := W'.refl _ htW'
      apply htW
      exact (h.le_of_le le'_t_t).mem_left

    use W', hW'
    have t_diff : t ∈ W'.S \ W.S := by tauto
    apply hseg.forall_lt_of_mem_diff at t_diff
    specialize t_diff b hbW
    exact t_diff.1


/- Once you define a structure, having little lemmas like this that describe its fields
can save having to unfold a complicated definition in full, and keep the context tidy.
Lemmas like this can be tagged `@[simp]`, which makes the simplifier use them automatically.
(This isn't appropriate for every lemma, but it is here; when would you ever not want to
immediately apply this kind of result?) -/
@[simp] theorem unionChain.le_iff (Ws : Set (WOSet α)) (hWs : IsChain Ws) :
    (unionChain Ws hWs).le x y ↔ ∃ W ∈ Ws, W.le x y := by
  simp [unionChain]

@[simp] theorem unionChain.lt_iff (Ws : Set (WOSet α)) (hWs : IsChain Ws) :
    (unionChain Ws hWs).lt x y ↔ ∃ W ∈ Ws, W.lt x y := by
  simp only [WOSet.lt, le_iff, ne_eq]
  tauto

@[simp] theorem unionChain.S_eq (Ws : Set (WOSet α)) (hWs : IsChain Ws) :
    (unionChain Ws hWs).S = ⋃ (W : Ws), (W : WOSet α).S := rfl

/-- Now we need to show that the union is an upper bound. -/
theorem unionChain_isUB (Ws : Set (WOSet α)) (hWs : IsChain Ws) :
    IsUB Ws (unionChain Ws hWs) := by
  intro W hW
  -- there are really two cases here. One is where `W` is above everything in the chain,
  -- in which case it is equal to the union. The other is where it is an initial segment
  -- of something above it in the chain. In this case, we argue it is also an initial
  -- segment of the whole chain.
  -- we handle the first case via contradiction.
  rw [WOSet.le_iff_eq_or_initialSegment, or_iff_not_imp_left]
  intro hne


  have h : ∃ W' ∈ Ws, IsInitialSegment W W' := by
    by_contra! h'
    apply hne
    have hS : W.S = (unionChain Ws hWs).S := by
      -- use `subset_antisymm_iff` and `simp`.
      simp [subset_antisymm_iff]
      constructor
      · intro x xW
        simp
        use W, hW
      intro W' W'Ws
      specialize h' W' W'Ws
      rw [←WOSet.lt_iff_initialSegment] at h'
      obtain (h''|h'') := hWs.le_or_lt_of_mem_of_mem W'Ws hW
      · exact WOSet.subset_of_le h''
      contradiction
    ext x y
    · constructor
      · intro xW
        simp
        use W
      simp
      intro W' W'Ws xW'
      specialize h' W' W'Ws
      rw [←WOSet.lt_iff_initialSegment] at h'
      obtain (h''|h'') := hWs.le_or_lt_of_mem_of_mem W'Ws hW
      · exact WOSet.subset_of_le h'' xW'
      contradiction
    constructor
    · intro le_x_y
      simp
      use W
    simp
    intro W' W'Ws le'_x_y
    specialize h' W' W'Ws
    rw [←WOSet.lt_iff_initialSegment] at h'
    obtain (h''|h'') := hWs.le_or_lt_of_mem_of_mem W'Ws hW
    · obtain (rfl|h'') := eq_or_lt_of_le h''
      · assumption
      rw [WOSet.lt_iff_initialSegment] at h''
      exact h''.le_of_le le'_x_y
    contradiction

  obtain ⟨W', hW', hWW'⟩ := h
  obtain ⟨x, hx, hWS⟩ := hWW'.eq_setOf_lt

  constructor
  · tauto
  use x
  simp only [unionChain.S_eq, iUnion_coe_set, mem_iUnion, exists_prop, hWS, unionChain.lt_iff]
  constructor
  · use W'
  apply eq_of_subset_of_subset <;> simp
  · intro y lt'_y_x
    use W'
  intro y V VWs Vlt_y_x
  obtain (h|lt_W'_V) := hWs.le_or_lt_of_mem_of_mem VWs hW'
  · obtain (rfl|h) := eq_or_lt_of_le h
    · assumption
    rw [WOSet.lt_iff_initialSegment] at h
    exact h.lt_of_lt Vlt_y_x

  rw [WOSet.lt_iff_initialSegment] at lt_W'_V
  exact (lt_W'_V.lt_iff_lt hx).2 Vlt_y_x


end Chain

section WOSet_univ

/-
There isn't much left :

(3) By Zorn's lemma, conclude that there is a maximal element of `Ω`.

We have done all the hard work already.
-/

theorem exists_WOSet_on_univ (α : Type*) : ∃ (wo : WOSet α), wo.S = univ := by
  have zorn_hyp : (C : Set (WOSet α)) → IsChain C → ∃ b, IsUB C b := by
    intros C C_isChain
    use unionChain C C_isChain, unionChain_isUB C C_isChain
  obtain ⟨m, hm⟩ := zorn zorn_hyp
  use m
  apply eq_univ_of_maximal; assumption

end WOSet_univ

/-
We are essentially done, but a little bit more tidying up is in order.
What we have produced is an example of own hand-rolled `WOSet` that well-orders the set `Univ`.
A better way to present this result is just that 'every type' has a well-order.

This is just repackaging, not mathematics; I've left a couple of `sorry`s to fill.
-/

section WO_type

-- A well-order on a type.
structure WellOrder (α : Type*) where
  (le : α → α → Prop)
  (refl : ∀ a, le a a)
  (antisymm : ∀ a b, le a b → le b a → a = b)
  (trans : ∀ a b c, le a b → le b c → le a c)
  (exists_min : ∀ (S : Set α), S.Nonempty → ∃ b ∈ S, ∀ x ∈ S, le b x)

noncomputable def WOSet.toWellOrder (W : WOSet α) (hW : W.S = univ) :
    WellOrder α where
  le := W.le
  refl x := W.refl x (by simp [hW])
  antisymm := W.antisymm
  trans := W.trans
  exists_min := by
    intros S
    have hyp : S ⊆ W.S := by simp [hW]
    exact W.exists_min S hyp

/-- This is a more palatable type-theoretic statement of the well-ordering principle.
Every type has a well-order.-/
theorem exists_wellOrder (α : Type*) : Nonempty (WellOrder α) := by
  obtain ⟨W, hW⟩ := exists_WOSet_on_univ α
  exact ⟨W.toWellOrder hW⟩


/- Finally, Let's double-check that we haven't broken mathematics.
Once you have filled in all the `sorry`s, uncommenting the command below should display the axioms
the proof used, one of which is `Classical.choice`.
I believe the only place this was used is the line `choose b hb using h_strictUB` from the
proof of Zorn's lemma. Once is enough, though!
-/

-- #print axioms exists_wellOrder

end WO_type
