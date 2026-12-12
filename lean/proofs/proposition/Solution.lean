import Target
import CubeProof

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  change (∃ color : CubeVertex (2 ^ n + 1) → Fin (2 ^ (2 ^ n - n + 1) + 2),
      goodCubeColoring color) ∧
    ∀ k, (∃ color : CubeVertex (2 ^ n + 1) → Fin k, goodCubeColoring color) →
      2 ^ (2 ^ n - n + 1) + 2 ≤ k
  refine ⟨upper_coloring n hn, ?_⟩
  rintro k ⟨color, hc⟩
  exact lower_coloring n k hn hc
