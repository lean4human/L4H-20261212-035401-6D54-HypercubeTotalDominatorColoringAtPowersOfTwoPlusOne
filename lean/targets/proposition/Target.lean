import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let dimension : ℕ := 2 ^ n + 1
    let Vertex := Fin dimension → Bool
    let adjacent : Vertex → Vertex → Prop := fun u v =>
      ∃ i : Fin dimension, u i ≠ v i ∧
        ∀ j : Fin dimension, j ≠ i → u j = v j
    let admitsColoring : ℕ → Prop := fun k =>
      ∃ color : Vertex → Fin k,
        Function.Surjective color ∧
        (∀ u v : Vertex, adjacent u v → color u ≠ color v) ∧
        (∀ u : Vertex, ∃ c : Fin k, ∀ v : Vertex, color v = c → adjacent u v)
    let candidate : ℕ := 2 ^ (2 ^ n - n + 1) + 2
    admitsColoring candidate ∧
      ∀ k : ℕ, admitsColoring k → candidate ≤ k
