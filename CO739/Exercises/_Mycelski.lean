/-
Mycelski's theorem : there are triangle-free graphs with arbitrarily large chromatic number.

Enter at your own risk.
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring
import Mathlib.Tactic


/-
Let G have n vertices v_1 ... v_n
The Mycielskian of G contains G as a subgraph, 
  and adds {u_1 ... u_n} and an extra vertex, w 
If G has ⟨v_i, v_j⟩ as edge, then M G has ⟨v_i, u_j⟩ and ⟨u_i, v_j⟩
Note that any ⟨u_i, u_j⟩ is not edge
w is connected to all u_i, and no v_i 

-/
def Mycielskian {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n ⊕ Fin n ⊕ Fin 1) where 
  Adj u v := match u, v with
  -- G is a subgraph
  | Sum.inl i, Sum.inl j => G.Adj i j 
  -- if v_i v_j then u_i v_j
  | Sum.inr (Sum.inl i), Sum.inl j => G.Adj i j 
  | Sum.inl i, Sum.inr (Sum.inl j) => G.Adj i j  
  -- u_i is disconnected from u_j 
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => False 
  -- w is connected to all u_i
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => True 
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => True
  -- w is disconnected from all v_i
  | Sum.inr (Sum.inr _), Sum.inl _ => False 
  | Sum.inl _, Sum.inr (Sum.inr _) => False
  -- w is not self connected 
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => False 

  symm := by 
    intro u v h
    split at h <;> try tauto

  loopless := by 
    intro u h
    split at h <;> simp at h

lemma Mycielskian.triangle_free_of_triangle_free 
    {n : ℕ} {G : SimpleGraph (Fin n)} (h : SimpleGraph.CliqueFree G 3) :
    SimpleGraph.CliqueFree (Mycielskian G) 3 := by 
  simp only [SimpleGraph.CliqueFree]
  intro t is_triangle
  obtain ⟨t_is_clique, card_eq⟩ := is_triangle
  -- maybe the easiest way is to get the three vertices in the finset directly 
  have : t.card ≠ 0 := by linarith 
  obtain ⟨a, ha⟩ := Finset.card_ne_zero.mp this; clear this 
  have : (t.erase a).card ≠ 0 := by 
    rw [Finset.card_erase_of_mem ha, card_eq]
    exact Ne.symm (Nat.zero_ne_add_one 1)
  obtain ⟨b, hb⟩ := Finset.card_ne_zero.mp this; clear this 
  have hb' : b ∈ t := by exact Finset.mem_of_mem_erase hb
  have : ((t.erase a).erase b).card ≠ 0 := by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha, card_eq]
    exact Ne.symm (Nat.zero_ne_add_one 0)
  obtain ⟨c, hc⟩ := Finset.card_ne_zero.mp this; clear this 
  have hc' : c ∈ t := by 
    have : c ∈ t.erase a := Finset.mem_of_mem_erase hc 
    exact Finset.mem_of_mem_erase this 
  have a_ne_b : a ≠ b := by 
    rintro rfl 
    exact Finset.not_mem_erase _ _ hb
  have a_ne_c : a ≠ c := by 
    rintro rfl 
    obtain ⟨_,hc⟩ := Finset.mem_erase.mp hc 
    exact Finset.not_mem_erase _ _ hc
  have b_ne_c : b ≠ c := by
    rintro rfl 
    exact Finset.not_mem_erase _ _ hc 
  sorry 

lemma Mycielskian.chromaticNumber_gt
    {n : ℕ} (G : SimpleGraph (Fin n)) : 
    G.chromaticNumber < (Mycielskian G).chromaticNumber := sorry 

lemma Mycielskian.chromaticNumber_le
    {n : ℕ} (G : SimpleGraph (Fin n)) :
    (Mycielskian G).chromaticNumber ≤ G.chromaticNumber + 1 := sorry

lemma Mycielskian.chromaticNumber_eq
    {n : ℕ} (G : SimpleGraph (Fin n)) : 
    (Mycielskian G).chromaticNumber = G.chromaticNumber + 1 := by 
  have h1 := chromaticNumber_gt G
  have h2 := chromaticNumber_le G
  replace h1 : G.chromaticNumber + 1 ≤ (Mycielskian G).chromaticNumber := by 
    exact ENat.add_one_le_of_lt h1
  exact h2.antisymm h1

def fin_equiv (n : ℕ) : Fin n ⊕ Fin n ⊕ Fin 1 ≃ Fin (2 * n + 1) := by 
  rw [two_mul]
  calc Fin n ⊕ (Fin n ⊕ Fin 1) 
  _ ≃ Fin n ⊕ Fin (n + 1) := Equiv.sumCongr (Equiv.refl _) finSumFinEquiv  
  _ ≃ Fin (n + n + 1) := finSumFinEquiv 

theorem exists_triangle_free_chromaticNumber_eq 
    {n m : ℕ} (hn : n + 1 = 2^m) (hm : 1 ≤ m) :
    ∃ (G : SimpleGraph (Fin n)), (SimpleGraph.CliqueFree G 3) ∧ G.chromaticNumber = m := by
  revert n
  obtain (m|m) := m
  · exfalso; linarith 
  induction m 
  case zero => 
    clear hm 
    intro n hn 
    replace hn : n = 1 := by 
      ring_nf at hn 
      rw [add_comm] at hn
      exact Nat.succ_inj.mp hn
    subst hn 
    use ⊥
    refine ⟨?_, ?_⟩ 
    · have : 2 ≤ 3 := by linarith 
      exact SimpleGraph.cliqueFree_bot this
    simp only [zero_add, Nat.cast_one]
    have : Nonempty (Fin 1) := ⟨0⟩ 
    exact SimpleGraph.chromaticNumber_bot 
  case succ m ih => 
    clear hm 
    have : 1 ≤ m + 1 := by linarith
    replace ih := @ih this
    clear this 
    intro n hn 
    let n' := (n + 1) / 2
    have n'_eq : 2 * n' = n + 1 := by
      simp only [n']
      replace hn : n + 1 = 2 ^ (m + 1) * 2 := by 
        rw [hn]; ring_nf
      rw [hn]
      simp only [ne_eq, not_false_eq_true, mul_div_cancel_right₀]
      conv => right; rw [mul_comm]
    have n'_ge_1 : 1 ≤ n' := by linarith 
    have ih_req : (n' - 1) + 1 = 2 ^ (m + 1) := by 
      simp only [Nat.sub_add_cancel n'_ge_1]
      have : 0 < 2 := by linarith 
      apply Nat.eq_of_mul_eq_mul_left this; clear this 
      rw [n'_eq, hn]
      ring_nf
    specialize ih ih_req 
    clear ih_req
    obtain ⟨G, hG_cliqueFree, G_chromaticNumber_eq⟩ := ih 
    have equiv_eq : 2 * (n' - 1) + 1 = n := by 
      rw [Nat.mul_sub_left_distrib 2 n', n'_eq, two_mul, Nat.sub_add_eq,
        Nat.add_sub_cancel]
      have : 1 ≤ n := by linarith
      rw [Nat.sub_add_cancel this]
    obtain equiv := fin_equiv (n' - 1)
    rw [equiv_eq] at equiv 
    have graph_iso := SimpleGraph.Iso.map equiv (Mycielskian G)
    use SimpleGraph.map equiv.toEmbedding (Mycielskian G) 
    refine ⟨?cliquefree, ?chromaticnumber⟩ 
    case cliquefree => 
      apply SimpleGraph.CliqueFree.comap graph_iso.symm.toEmbedding 
      apply Mycielskian.triangle_free_of_triangle_free hG_cliqueFree
    case chromaticnumber => 
      rw [Nat.cast_add, Nat.cast_one]
      rw [←G_chromaticNumber_eq, ←Mycielskian.chromaticNumber_eq G]
      refine eq_of_le_of_le ?_ ?_ 
      · exact SimpleGraph.chromaticNumber_mono_of_embedding graph_iso.symm.toEmbedding
      exact SimpleGraph.chromaticNumber_mono_of_embedding graph_iso.toEmbedding 