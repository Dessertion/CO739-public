/-
Mycelski's theorem : there are triangle-free graphs with arbitrarily large chromatic number.

Enter at your own risk.
-/
import Mathlib.Combinatorics.SimpleGraph.Coloring

theorem exists_triangle_free_chromaticNumber_eq {n m : ℕ} (hn : n + 1 = 2^m) :
    ∃ (G : SimpleGraph (Fin n)), (SimpleGraph.CliqueFree G 3) ∧ G.chromaticNumber = m := by
  sorry
