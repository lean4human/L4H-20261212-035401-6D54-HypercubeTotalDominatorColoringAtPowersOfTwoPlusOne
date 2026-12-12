import Mathlib

open scoped BigOperators


abbrev CubeVertex (d : ℕ) := Fin d → Bool

def flipBit {d : ℕ} (u : CubeVertex d) (i : Fin d) : CubeVertex d :=
  Function.update u i (!u i)

def cubeAdjacent {d : ℕ} (u v : CubeVertex d) : Prop :=
  ∃ i : Fin d, u i ≠ v i ∧ ∀ j : Fin d, j ≠ i → u j = v j

@[simp] theorem flipBit_same {d : ℕ} (u : CubeVertex d) (i : Fin d) :
    flipBit u i i = !u i := Function.update_self i _ u

theorem flipBit_other {d : ℕ} (u : CubeVertex d) (i j : Fin d) (h : j ≠ i) :
    flipBit u i j = u j := Function.update_of_ne h _ _

theorem flipBit_ne_self {d : ℕ} (u : CubeVertex d) (i : Fin d) : flipBit u i ≠ u := by
  intro h
  have h' := congrFun h i
  rw [flipBit_same] at h'
  cases hbool : u i <;> simp_all

theorem flipBit_inj {d : ℕ} (u : CubeVertex d) :
    Function.Injective (flipBit u) := by
  intro i j h
  by_contra! hn
  have he := congrFun h i
  rw [flipBit_same, flipBit_other u j i hn] at he
  cases hbool : u i <;> simp_all

theorem flipBit_twice {d : ℕ} (u : CubeVertex d) (i : Fin d) :
    flipBit (flipBit u i) i = u := by
  funext j
  by_cases h : j = i
  · subst j
    rw [flipBit_same, flipBit_same, Bool.not_not]
  · rw [flipBit_other _ _ _ h, flipBit_other _ _ _ h]

theorem flipBit_comm {d : ℕ} (u : CubeVertex d) (i j : Fin d) :
    flipBit (flipBit u i) j = flipBit (flipBit u j) i := by
  by_cases he : i = j
  · subst j
    rfl
  have hne : j ≠ i := Ne.symm he
  funext k
  by_cases hi : k = i
  · subst k
    rw [flipBit_other _ _ _ he, flipBit_same, flipBit_same, flipBit_other _ _ _ he]
  · by_cases hj : k = j
    · subst k
      rw [flipBit_other _ _ _ hne, flipBit_same, flipBit_same, flipBit_other _ _ _ hne]
    · simp only [flipBit_other _ _ _ hi, flipBit_other _ _ _ hj]

theorem cubeAdjacent_iff_flip {d : ℕ} {u v : CubeVertex d} :
    cubeAdjacent u v ↔ ∃ i : Fin d, v = flipBit u i := by
  constructor
  · rintro ⟨i, h, h'⟩
    refine ⟨i, ?_⟩
    funext j
    by_cases hj : j = i
    · subst j
      rw [flipBit_same]
      cases hu : u i <;> cases hv : v i <;> simp_all
    · rw [flipBit_other _ _ _ hj]
      exact (h' j hj).symm
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_, ?_⟩
    · rw [flipBit_same]
      cases u i <;> decide
    · intro j hj
      exact (flipBit_other _ _ _ hj).symm

theorem cubeAdjacent_symm {d : ℕ} {u v : CubeVertex d} (h : cubeAdjacent u v) :
    cubeAdjacent v u := by
  obtain ⟨i, h₁, h₂⟩ := h
  exact ⟨i, h₁.symm, fun j hj => (h₂ j hj).symm⟩

noncomputable def openNeighbors {d : ℕ} (u : CubeVertex d) : Finset (CubeVertex d) := by
  classical
  exact Finset.univ.image (flipBit u)

theorem mem_openNeighbors {d : ℕ} {u v : CubeVertex d} :
    v ∈ openNeighbors u ↔ cubeAdjacent u v := by
  classical
  unfold openNeighbors
  rw [Finset.mem_image, cubeAdjacent_iff_flip]
  simp only [Finset.mem_univ, true_and]
  exact exists_congr fun _ => eq_comm

theorem card_openNeighbors {d : ℕ} (u : CubeVertex d) : (openNeighbors u).card = d := by
  classical
  unfold openNeighbors
  rw [Finset.card_image_of_injective _ (flipBit_inj u)]
  simp



theorem adjacent_two_differences {d : ℕ} {u v : CubeVertex d} (hadj : cubeAdjacent u v)
    {i j : Fin d} (hi : u i ≠ v i) (hj : u j ≠ v j) : i = j := by
  obtain ⟨k, _, hk⟩ := hadj
  have hi' : i = k := by by_contra hn; exact hi (hk i hn)
  have hj' : j = k := by by_contra hn; exact hj (hk j hn)
  exact hi'.trans hj'.symm

theorem commonNeighbors_doubleFlip {d : ℕ} (u : CubeVertex d) (i j : Fin d) (hij : i ≠ j) :
    ∀ v, (cubeAdjacent u v ∧ cubeAdjacent (flipBit (flipBit u i) j) v) ↔
      v = flipBit u i ∨ v = flipBit u j := by
  intro v
  constructor
  · rintro ⟨hv, hw⟩
    obtain ⟨k, rfl⟩ := cubeAdjacent_iff_flip.mp hv
    by_cases hki : k = i
    · exact Or.inl (congrArg (flipBit u) hki)
    by_cases hkj : k = j
    · exact Or.inr (congrArg (flipBit u) hkj)
    have hdi : flipBit (flipBit u i) j i ≠ flipBit u k i := by
      rw [flipBit_other _ _ _ hij, flipBit_same, flipBit_other _ _ _ (Ne.symm hki)]
      cases u i <;> decide
    have hdj : flipBit (flipBit u i) j j ≠ flipBit u k j := by
      rw [flipBit_same, flipBit_other _ _ _ (Ne.symm hij), flipBit_other _ _ _ (Ne.symm hkj)]
      cases u j <;> decide
    exact False.elim (hij (adjacent_two_differences hw hdi hdj))
  · rintro (rfl | rfl)
    · exact ⟨cubeAdjacent_iff_flip.mpr ⟨i, rfl⟩,
        cubeAdjacent_symm (cubeAdjacent_iff_flip.mpr ⟨j, rfl⟩)⟩
    · constructor
      · exact cubeAdjacent_iff_flip.mpr ⟨j, rfl⟩
      · rw [flipBit_comm]
        exact cubeAdjacent_symm (cubeAdjacent_iff_flip.mpr ⟨i, rfl⟩)

theorem card_inter_neighbors {d : ℕ} {u v : CubeVertex d} (hne : u ≠ v) :
    (openNeighbors u ∩ openNeighbors v).card = 0 ∨
      (openNeighbors u ∩ openNeighbors v).card = 2 := by
  classical
  by_cases h : ∃ z, cubeAdjacent u z ∧ cubeAdjacent v z
  · obtain ⟨z, hu, hv⟩ := h
    obtain ⟨i, hi⟩ := cubeAdjacent_iff_flip.mp (cubeAdjacent_symm hu)
    obtain ⟨j, hj⟩ := cubeAdjacent_iff_flip.mp (cubeAdjacent_symm hv)
    have hij : i ≠ j := by
      intro he
      apply hne
      rw [hi, hj, he]
    have hdouble : v = flipBit (flipBit u i) j := by
      rw [hi, flipBit_twice, ← hj]
    have he : openNeighbors u ∩ openNeighbors v = {flipBit u i, flipBit u j} := by
      ext x
      simp only [Finset.mem_inter, mem_openNeighbors, Finset.mem_insert, Finset.mem_singleton]
      rw [hdouble]
      exact commonNeighbors_doubleFlip u i j hij x
    right
    rw [he, Finset.card_insert_of_notMem]
    · simp
    · simpa using fun h => hij (flipBit_inj u h)
  · left
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hu, hv⟩ := Finset.mem_inter.mp hz
    exact h ⟨z, mem_openNeighbors.mp hu, mem_openNeighbors.mp hv⟩



theorem cubeAdjacent_ne {d : ℕ} {u v : CubeVertex d} (h : cubeAdjacent u v) : u ≠ v := by
  intro he
  subst v
  obtain ⟨i, h, _⟩ := h
  exact h rfl

theorem doubleFlip_not_adjacent {d : ℕ} (u : CubeVertex d) {i j : Fin d} (hij : i ≠ j) :
    ¬ cubeAdjacent u (flipBit (flipBit u i) j) := by
  intro ha
  have hi : u i ≠ flipBit (flipBit u i) j i := by
    rw [flipBit_other _ _ _ hij, flipBit_same]
    cases u i <;> decide
  have hj : u j ≠ flipBit (flipBit u i) j j := by
    rw [flipBit_same, flipBit_other _ _ _ (Ne.symm hij)]
    cases u j <;> decide
  exact hij (adjacent_two_differences ha hi hj)

theorem adjacent_no_common_neighbor {d : ℕ} {u v : CubeVertex d} (h : cubeAdjacent u v)
    {z : CubeVertex d} (hu : cubeAdjacent u z) (hv : cubeAdjacent v z) : False := by
  obtain ⟨i, hi⟩ := cubeAdjacent_iff_flip.mp (cubeAdjacent_symm hu)
  obtain ⟨j, hj⟩ := cubeAdjacent_iff_flip.mp (cubeAdjacent_symm hv)
  have hij : i ≠ j := by
    intro he
    exact cubeAdjacent_ne h (by rw [hi, hj, he])
  have hdouble : v = flipBit (flipBit u i) j := by rw [hi, flipBit_twice, ← hj]
  rw [hdouble] at h
  exact doubleFlip_not_adjacent u hij h

noncomputable def closedBall {d : ℕ} (u : CubeVertex d) : Finset (CubeVertex d) := by
  classical
  exact insert u (openNeighbors u)

theorem mem_closedBall {d : ℕ} {u v : CubeVertex d} :
    v ∈ closedBall u ↔ v = u ∨ cubeAdjacent u v := by
  classical
  simp [closedBall, mem_openNeighbors]

theorem card_closedBall {d : ℕ} (u : CubeVertex d) : (closedBall u).card = d + 1 := by
  classical
  have h : u ∉ openNeighbors u := fun hm => cubeAdjacent_ne (mem_openNeighbors.mp hm) rfl
  rw [closedBall, Finset.card_insert_of_notMem h, card_openNeighbors]

theorem card_inter_closedBall {d : ℕ} {u v : CubeVertex d} (hne : u ≠ v) :
    (closedBall u ∩ closedBall v).card = 0 ∨ (closedBall u ∩ closedBall v).card = 2 := by
  classical
  by_cases ha : cubeAdjacent u v
  · have he : closedBall u ∩ closedBall v = {u, v} := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, mem_closedBall]
      constructor
      · rintro ⟨rfl | hz, hv⟩
        · exact Or.inl rfl
        rcases hv with rfl | hv
        · exact Or.inr rfl
        · exact False.elim (adjacent_no_common_neighbor ha hz hv)
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, Or.inr (cubeAdjacent_symm ha)⟩
        · exact ⟨Or.inr ha, Or.inl rfl⟩
    right
    rw [he, Finset.card_insert_of_notMem]
    · simp
    · simpa using hne
  · have hna : ¬ cubeAdjacent v u := fun h => ha (cubeAdjacent_symm h)
    have he : closedBall u ∩ closedBall v = openNeighbors u ∩ openNeighbors v := by
      ext z
      simp only [Finset.mem_inter, mem_closedBall, mem_openNeighbors]
      constructor
      · rintro ⟨rfl | hz, hv⟩
        · rcases hv with he | hv
          · exact False.elim (hne he)
          · exact False.elim (hna hv)
        rcases hv with rfl | hv
        · exact False.elim (ha hz)
        · exact ⟨hz, hv⟩
      · rintro ⟨hu, hv⟩
        exact ⟨Or.inr hu, Or.inr hv⟩
    rw [he]
    exact card_inter_neighbors hne



theorem mem_closedBall_symm {d : ℕ} {u v : CubeVertex d} :
    u ∈ closedBall v ↔ v ∈ closedBall u := by
  rw [mem_closedBall, mem_closedBall]
  exact or_congr eq_comm ⟨cubeAdjacent_symm, cubeAdjacent_symm⟩

noncomputable def coverMultiplicity {d : ℕ} (centers : Finset (CubeVertex d)) (x : CubeVertex d) :
    ℕ := by
  classical
  exact (centers ∩ closedBall x).card

theorem sum_coverMultiplicity {d : ℕ} (centers area : Finset (CubeVertex d)) :
    (∑ x ∈ area, coverMultiplicity centers x) = ∑ c ∈ centers, (area ∩ closedBall c).card := by
  classical
  have hcard (s : Finset (CubeVertex d)) (x : CubeVertex d) :
      (s ∩ closedBall x).card = ∑ y ∈ s, if y ∈ closedBall x then 1 else 0 := by
    rw [Finset.sum_boole]
    congr 1
  unfold coverMultiplicity
  simp_rw [hcard]
  rw [Finset.sum_comm]
  congr 1
  ext c
  congr 1
  ext x
  exact if_congr (mem_closedBall_symm (u := c) (v := x)) rfl rfl

theorem even_sum_multiplicity_off_centers {d : ℕ} (centers : Finset (CubeVertex d))
    {x : CubeVertex d} (hx : x ∉ centers) :
    Even (∑ y ∈ closedBall x, coverMultiplicity centers y) := by
  classical
  rw [sum_coverMultiplicity]
  apply Finset.even_sum
  intro c hc
  have hne : x ≠ c := fun h => hx (h ▸ hc)
  rcases card_inter_closedBall hne with hz | ht
  · rw [hz]
    decide
  · rw [ht]
    decide



theorem excess_near_off_centers {d : ℕ} (hd : Even d)
    (centers : Finset (CubeVertex d)) (hcover : ∀ y, 1 ≤ coverMultiplicity centers y)
    {x : CubeVertex d} (hx : x ∉ centers) :
    ∃ y ∈ closedBall x, 2 ≤ coverMultiplicity centers y := by
  by_contra! hb
  have he : ∀ y ∈ closedBall x, coverMultiplicity centers y = 1 := fun y hy =>
    le_antisymm (by have := hb y hy; omega) (hcover y)
  have h := even_sum_multiplicity_off_centers centers hx
  rw [Finset.sum_const_nat he, Nat.mul_one, card_closedBall] at h
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := hd
  omega

theorem even_cube_excess_estimates {d : ℕ} (hd : Even d)
    (centers : Finset (CubeVertex d)) (hcover : ∀ y, 1 ≤ coverMultiplicity centers y) :
    ∃ excess : ℕ, Fintype.card (CubeVertex d) + excess = (d + 1) * centers.card ∧
      Fintype.card (CubeVertex d) ≤ centers.card + (d - 1) * excess := by
  classical
  let excess := ∑ y : CubeVertex d, (coverMultiplicity centers y - 1)
  let excessSet := Finset.univ.filter fun y : CubeVertex d => 2 ≤ coverMultiplicity centers y
  have hmean : Fintype.card (CubeVertex d) + excess = (d + 1) * centers.card := by
    have h1 : (∑ y : CubeVertex d, (1 : ℕ)) = Fintype.card (CubeVertex d) := by simp
    rw [← h1]
    dsimp [excess]
    rw [← Finset.sum_add_distrib]
    simp_rw [Nat.add_sub_of_le (hcover _)]
    rw [sum_coverMultiplicity]
    simp [card_closedBall, Nat.mul_comm]
  have hcount : excessSet.card ≤ excess := by
    have hcard : excessSet.card = ∑ y : CubeVertex d,
        if 2 ≤ coverMultiplicity centers y then 1 else 0 := by
      simp [excessSet, Finset.sum_boole]
    rw [hcard]
    apply Finset.sum_le_sum
    intro y _
    split <;> omega
  have hmem : Finset.univ \ centers ⊆ excessSet.biUnion (fun y => closedBall y \ centers) := by
    intro x hx
    have hn := (Finset.mem_sdiff.mp hx).2
    obtain ⟨y, hy, hy'⟩ := excess_near_off_centers hd centers hcover hn
    exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'⟩,
      Finset.mem_sdiff.mpr ⟨mem_closedBall_symm.mp hy, hn⟩⟩
  have hs : (Finset.univ \ centers).card ≤ excessSet.card * (d - 1) := by
    apply (Finset.card_le_card hmem).trans
    apply Finset.card_biUnion_le_card_mul
    intro y hy
    have hy' : 2 ≤ coverMultiplicity centers y := (Finset.mem_filter.mp hy).2
    rw [Finset.card_sdiff, card_closedBall]
    change d + 1 - coverMultiplicity centers y ≤ d - 1
    omega
  refine ⟨excess, hmean, ?_⟩
  have hmono := Nat.mul_le_mul_right (d - 1) hcount
  have hpartition := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ centers)
  rw [Finset.card_univ] at hpartition
  rw [Nat.mul_comm (d - 1) excess]
  omega




theorem evenCube_cover_lower (m vertices centers excess : ℕ) (hm : 0 < m)
    (hmean : vertices + excess = (m + 1) * centers)
    (hcover : vertices ≤ centers + (m - 1) * excess) :
    vertices ≤ m * centers := by
  have hd : m - 1 + 1 = m := by omega
  have hmul := Nat.mul_le_mul_left (m - 1) hmean.le
  have hmul' := Nat.mul_le_mul_left (m - 1) hmean.ge
  have hbound : m * vertices ≤ m * (m * centers) := by
    nlinarith
  exact Nat.le_of_mul_le_mul_left hbound hm

theorem totalDominator_class_count
    (d side required goodLeft goodRight bad usedLeft usedRight : ℕ)
    (hd : 5 ≤ d) (hr : 0 < required)
    (hside : side = required * (d - 1))
    (hLeft : required ≤ goodLeft) (hRight : required ≤ goodRight)
    (hUsedLeft : usedLeft ≤ side) (hUsedRight : usedRight ≤ side)
    (hCapLeft : side + usedLeft ≤ goodLeft * (d + 1))
    (hCapRight : side + usedRight ≤ goodRight * (d + 1))
    (hcover : bad = 0 → usedLeft = side ∧ usedRight = side)
    (hbad : bad = 1 → (side - usedLeft) + (side - usedRight) ≤ side)
    (hbadFive : bad = 1 → d = 5 → (side - usedLeft) + (side - usedRight) < side) :
    2 * required + 2 ≤ goodLeft + goodRight + bad := by
  by_contra! hsmall
  have hb : bad ≤ 1 := by omega
  have hsub : d - 1 + 1 = d := by omega
  have hbound : 4 * required ≤ side := by
    rw [hside, Nat.mul_comm 4]
    exact Nat.mul_le_mul_left _ (by omega)
  by_cases hnone : bad = 0
  · have ⟨hL, hR⟩ := hcover hnone
    have ht : side + side ≤ required * (d + 1) := by
      by_cases h : goodLeft = required
      · simpa [h, hL] using hCapLeft
      · have he : goodRight = required := by omega
        simpa [he, hR] using hCapRight
    have aux : 0 < required * (d - 3) := Nat.mul_pos hr (by omega)
    have eq : d - 1 = (d - 3) + 2 := by omega
    have eq' : d + 1 = (d - 3) + 4 := by omega
    rw [eq] at hside
    rw [eq'] at ht
    nlinarith
  · have hone : bad = 1 := by omega
    have hl : goodLeft = required := by omega
    have hrr : goodRight = required := by omega
    rw [hl] at hCapLeft
    rw [hrr] at hCapRight
    have hl' : usedLeft ≤ 2 * required := by nlinarith
    have hr' : usedRight ≤ 2 * required := by nlinarith
    have hbad' := hbad hone
    have hle : side ≤ 4 * required := by omega
    by_cases he : d = 5
    · have hs := hbadFive hone he
      omega
    · have hw : 5 * required ≤ side := by
        rw [hside, Nat.mul_comm 5]
        exact Nat.mul_le_mul_left _ (by omega)
      omega





def cubeBit (b : Bool) : ZMod 2 := if b then 1 else 0

theorem cubeBit_not (b : Bool) : cubeBit (!b) = cubeBit b + 1 := by cases b <;> decide

theorem cubeBit_injective : Function.Injective cubeBit := by
  intro a b he
  cases a <;> cases b <;> simp [cubeBit] at *

noncomputable def bitBool (a : ZMod 2) : Bool := decide (a = 1)

@[simp] theorem cubeBit_bitBool (a : ZMod 2) : cubeBit (bitBool a) = a := by
  exact (by decide : ∀ b : ZMod 2, cubeBit (bitBool b) = b) a

theorem zmodTwo_same_or_add_one (a b : ZMod 2) : b = a ∨ b = a + 1 := by
  exact (by decide : ∀ x y : ZMod 2, y = x ∨ y = x + 1) a b

theorem add_one_ne_self_zmodTwo (a : ZMod 2) : a + 1 ≠ a := by
  intro h
  have h' : a + 1 = a + 0 := by simp [h]
  exact (by decide : (1 : ZMod 2) ≠ 0) (add_left_cancel h')

noncomputable def cubeParity {d : ℕ} (u : CubeVertex d) : ZMod 2 :=
  ∑ i, cubeBit (u i)

theorem sum_flip_split {d : ℕ} {A : Type*} [AddCommMonoid A] (f : Fin d → Bool → A)
    (u : CubeVertex d) (i : Fin d) :
    (∑ j, f j (flipBit u i j)) =
      (∑ j ∈ (Finset.univ : Finset (Fin d)).erase i, f j (u j)) + f i (! u i) := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), flipBit_same]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [flipBit_other u i j (Finset.ne_of_mem_erase hj)]

theorem cubeParity_flip {d : ℕ} (u : CubeVertex d) (i : Fin d) :
    cubeParity (flipBit u i) = cubeParity u + 1 := by
  unfold cubeParity
  rw [sum_flip_split, cubeBit_not, ← add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ i)]

theorem cubeAdjacent_parity {d : ℕ} {u v : CubeVertex d} (h : cubeAdjacent u v) :
    cubeParity v = cubeParity u + 1 := by
  obtain ⟨i, rfl⟩ := cubeAdjacent_iff_flip.mp h
  exact cubeParity_flip u i

theorem cubeAdjacent_parity_ne {d : ℕ} {u v : CubeVertex d} (h : cubeAdjacent u v) :
    cubeParity v ≠ cubeParity u := by
  rw [cubeAdjacent_parity h]
  exact add_one_ne_self_zmodTwo _

def cubeStrip {m : ℕ} (u : CubeVertex (m + 1)) : CubeVertex m :=
  fun i => u i.castSucc

noncomputable def cubeLift {m : ℕ} (p : ZMod 2) (u : CubeVertex m) : CubeVertex (m + 1) :=
  Fin.snoc u (bitBool (p - cubeParity u))

@[simp] theorem cubeStrip_lift {m : ℕ} (p : ZMod 2) (u : CubeVertex m) :
    cubeStrip (cubeLift p u) = u := by
  funext i
  simp [cubeStrip, cubeLift, Fin.snoc_castSucc]

theorem cubeParity_split {m : ℕ} (u : CubeVertex (m + 1)) :
    cubeParity u = cubeParity (cubeStrip u) + cubeBit (u (Fin.last m)) := by
  unfold cubeParity
  rw [Fin.sum_univ_castSucc]
  rfl

@[simp] theorem cubeParity_lift {m : ℕ} (p : ZMod 2) (u : CubeVertex m) :
    cubeParity (cubeLift p u) = p := by
  rw [cubeParity_split, cubeStrip_lift]
  simp [cubeLift]

theorem cubeLift_strip {m : ℕ} (u : CubeVertex (m + 1)) :
    cubeLift (cubeParity u) (cubeStrip u) = u := by
  unfold cubeLift
  have hh : bitBool (cubeParity u - cubeParity (cubeStrip u)) = u (Fin.last m) := by
    apply cubeBit_injective
    rw [cubeBit_bitBool, cubeParity_split]
    abel
  rw [hh]
  exact Fin.snoc_init_self u

theorem cubeStrip_injective_on_parity {m : ℕ} {u v : CubeVertex (m + 1)}
    (hp : cubeParity u = cubeParity v) (hs : cubeStrip u = cubeStrip v) : u = v := by
  rw [← cubeLift_strip u, hp, hs, cubeLift_strip]

theorem strip_mem_closedBall_of_adjacent {m : ℕ} {u v : CubeVertex (m + 1)}
    (h : cubeAdjacent u v) : cubeStrip v ∈ closedBall (cubeStrip u) := by
  rw [mem_closedBall]
  obtain ⟨i, hi, hrest⟩ := h
  refine Fin.lastCases ?_ (fun j => ?_) i hi hrest
  · intro _ hlast
    left
    funext j
    exact (hlast j.castSucc (Fin.castSucc_ne_last j)).symm
  · intro hneq hother
    right
    refine ⟨j, hneq, ?_⟩
    intro k hk
    exact hother k.castSucc (fun h => hk (Fin.castSucc_injective _ h))

theorem adjacent_of_strip_mem_closedBall {m : ℕ} {u v : CubeVertex (m + 1)}
    (hp : cubeParity v ≠ cubeParity u)
    (h : cubeStrip v ∈ closedBall (cubeStrip u)) : cubeAdjacent u v := by
  rw [mem_closedBall] at h
  rcases h with heq | hadj
  · refine ⟨Fin.last m, ?_, ?_⟩
    · intro hl
      apply hp
      rw [cubeParity_split v, cubeParity_split u, heq, hl]
    · intro j hne
      refine Fin.lastCases (fun h => (h rfl).elim) (fun i _ => ?_) j hne
      exact (congrFun heq i).symm
  · have hv := cubeAdjacent_parity hadj
    obtain ⟨i, hi, hrest⟩ := hadj
    have hq : cubeParity v = cubeParity u + 1 :=
      (zmodTwo_same_or_add_one (cubeParity u) (cubeParity v)).resolve_left hp
    have hl : u (Fin.last m) = v (Fin.last m) := by
      apply cubeBit_injective
      rw [cubeParity_split v, cubeParity_split u, hv] at hq
      linear_combination -hq
    refine ⟨i.castSucc, hi, ?_⟩
    intro j hne
    refine Fin.lastCases (fun _ => hl) (fun k hk => ?_) j hne
    exact hrest k (fun he => hk (by rw [he]))





noncomputable def cubeLabels (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → ZMod 2) :=
  Fintype.equivOfCardEq (by simp [ZMod.card])

noncomputable def syndromeHom (n : ℕ) : (Fin (2 ^ n) → ZMod 2) →+ (Fin n → ZMod 2) where
  toFun word := ∑ i, word i • cubeLabels n i
  map_zero' := by simp
  map_add' x y := by
    change (∑ i, (x i + y i) • cubeLabels n i) =
      (∑ i, x i • cubeLabels n i) + ∑ i, y i • cubeLabels n i
    simp [add_smul, Finset.sum_add_distrib]

theorem syndromeHom_surjective (n : ℕ) : Function.Surjective (syndromeHom n) := by
  intro v
  let i := (cubeLabels n).symm v
  refine ⟨fun j => if j = i then 1 else 0, ?_⟩
  change (∑ j, (if j = i then (1 : ZMod 2) else 0) • cubeLabels n j) = v
  simp [i, ite_smul]

noncomputable def syndrome (n : ℕ) (u : CubeVertex (2 ^ n)) : Fin n → ZMod 2 :=
  syndromeHom n (fun i => cubeBit (u i))

theorem syndrome_flip (n : ℕ) (u : CubeVertex (2 ^ n)) (i : Fin (2 ^ n)) :
    syndrome n (flipBit u i) = syndrome n u + cubeLabels n i := by
  change (∑ j, cubeBit (flipBit u i j) • cubeLabels n j) =
    (∑ j, cubeBit (u j) • cubeLabels n j) + cubeLabels n i
  rw [sum_flip_split (fun j b => cubeBit b • cubeLabels n j), cubeBit_not, add_smul, one_smul, ← add_assoc,
    Finset.sum_erase_add _ _ (Finset.mem_univ i)]

theorem double_zmodTwo (x : ZMod 2) : x + x = 0 :=
  (by decide : ∀ b : ZMod 2, b + b = 0) x

noncomputable def radiusOneCode (n : ℕ) : Finset (CubeVertex (2 ^ n)) := by
  classical
  exact Finset.univ.filter fun u => syndrome n u = 0

@[simp] theorem mem_radiusOneCode (n : ℕ) (u : CubeVertex (2 ^ n)) :
    u ∈ radiusOneCode n ↔ syndrome n u = 0 := by
  classical
  simp [radiusOneCode]

theorem code_covers (n : ℕ) (u : CubeVertex (2 ^ n)) :
    ∃ v ∈ radiusOneCode n, v ∈ closedBall u := by
  let i := (cubeLabels n).symm (syndrome n u)
  refine ⟨flipBit u i, ?_, ?_⟩
  · rw [mem_radiusOneCode, syndrome_flip]
    dsimp [i]
    rw [Equiv.apply_symm_apply]
    funext j
    exact double_zmodTwo _
  · exact mem_closedBall.mpr (Or.inr (cubeAdjacent_iff_flip.mpr ⟨i, rfl⟩))

theorem pow_sub_mul (n : ℕ) : 2 ^ (2 ^ n - n) * 2 ^ n = 2 ^ (2 ^ n) := by
  rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt Nat.lt_two_pow_self)]

theorem kernel_card (n : ℕ) : Nat.card (syndromeHom n).ker = 2 ^ (2 ^ n - n) := by
  have h := AddSubgroup.card_ker_mul_card_of_surjective (syndromeHom_surjective n)
  have hc (k : ℕ) : Nat.card (Fin k → ZMod 2) = 2 ^ k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [hc, hc] at h
  exact Nat.mul_right_cancel (by positivity : 0 < 2 ^ n) (h.trans (pow_sub_mul n).symm)

theorem code_card (n : ℕ) : (radiusOneCode n).card = 2 ^ (2 ^ n - n) := by
  classical
  let e : (radiusOneCode n : Type) ≃ (syndromeHom n).ker := {
    toFun := fun u => ⟨fun i => cubeBit (u.1 i), (mem_radiusOneCode n u.1).mp u.2⟩
    invFun := fun x => ⟨fun i => bitBool (x.1 i), by
      rw [mem_radiusOneCode]
      have h : (fun i => cubeBit (bitBool (x.1 i))) = x.1 := by funext i; simp
      unfold syndrome
      rw [h]
      exact x.2⟩
    left_inv := fun u => by
      apply Subtype.ext
      funext i
      apply cubeBit_injective
      exact cubeBit_bitBool _
    right_inv := fun x => by
      apply Subtype.ext
      funext i
      exact cubeBit_bitBool _
  }
  have h := Nat.card_congr e
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h
  rw [h, kernel_card]

theorem even_cube_cover_bound {m : ℕ} (hm : 0 < m) (heven : Even m)
    (centers : Finset (CubeVertex m)) (hcover : ∀ v, ∃ u ∈ centers, u ∈ closedBall v) :
    2 ^ m ≤ m * centers.card := by
  classical
  have hmult (v : CubeVertex m) : 1 ≤ coverMultiplicity centers v := by
    obtain ⟨u, hu, hv⟩ := hcover v
    exact Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨hu, hv⟩⟩
  obtain ⟨excess, ha, hb⟩ := even_cube_excess_estimates heven centers hmult
  have hc : Fintype.card (CubeVertex m) = 2 ^ m := by simp [CubeVertex]
  rw [hc] at ha hb
  exact evenCube_cover_lower m _ _ _ hm ha hb

theorem oneSide_lower (n : ℕ) (hn : 2 ≤ n) {p : ZMod 2}
    (centers : Finset (CubeVertex (2 ^ n + 1)))
    (hcover : ∀ v, cubeParity v = p + 1 → ∃ u ∈ centers, cubeAdjacent v u) :
    2 ^ (2 ^ n - n) ≤ centers.card := by
  classical
  let shadow := centers.image cubeStrip
  have hcover' (v : CubeVertex (2 ^ n)) : ∃ u ∈ shadow, u ∈ closedBall v := by
    obtain ⟨u, hu, huv⟩ := hcover (cubeLift (p + 1) v) (by simp)
    refine ⟨cubeStrip u, Finset.mem_image_of_mem _ hu, ?_⟩
    simpa using strip_mem_closedBall_of_adjacent huv
  have heven : Even (2 ^ n) := (even_two.pow_of_ne_zero (by omega))
  have h := even_cube_cover_bound (by positivity) heven shadow hcover'
  have h' := (pow_sub_mul n).le.trans (by rw [Nat.mul_comm]; exact h : 2 ^ (2 ^ n) ≤ shadow.card * 2 ^ n)
  have hmul := (Nat.le_of_mul_le_mul_right h' (by positivity : 0 < 2 ^ n))
  exact hmul.trans Finset.card_image_le




noncomputable def parityVertices (m : ℕ) (p : ZMod 2) : Finset (CubeVertex (m + 1)) := by
  classical
  exact Finset.univ.filter fun v => cubeParity v = p

@[simp] theorem mem_parityVertices {m : ℕ} {p : ZMod 2} {v : CubeVertex (m + 1)} :
    v ∈ parityVertices m p ↔ cubeParity v = p := by
  classical
  simp [parityVertices]

theorem parityVertices_card (m : ℕ) (p : ZMod 2) :
    (parityVertices m p).card = 2 ^ m := by
  classical
  have he : parityVertices m p = Finset.univ.image (cubeLift p) := by
    ext v
    simp only [mem_parityVertices, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨cubeStrip v, by rw [← h, cubeLift_strip]⟩
    · rintro ⟨u, rfl⟩
      exact cubeParity_lift p u
  rw [he, Finset.card_image_of_injective]
  · simp [CubeVertex]
  · intro u v h
    simpa using congrArg cubeStrip h

noncomputable def liftedCode (n : ℕ) (p : ZMod 2) : Finset (CubeVertex (2 ^ n + 1)) := by
  classical
  exact (radiusOneCode n).image (cubeLift p)

theorem liftedCode_card (n : ℕ) (p : ZMod 2) :
    (liftedCode n p).card = 2 ^ (2 ^ n - n) := by
  classical
  rw [liftedCode, Finset.card_image_of_injective]
  · exact code_card n
  · intro a b h
    simpa using congrArg cubeStrip h

theorem liftedCode_parity {n : ℕ} {p : ZMod 2} {v : CubeVertex (2 ^ n + 1)}
    (hv : v ∈ liftedCode n p) : cubeParity v = p := by
  classical
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
  exact cubeParity_lift p w

noncomputable def allCode (n : ℕ) : Finset (CubeVertex (2 ^ n + 1)) := by
  classical
  exact liftedCode n 0 ∪ liftedCode n 1

theorem mem_allCode_iff {n : ℕ} {v : CubeVertex (2 ^ n + 1)} :
    v ∈ allCode n ↔ cubeStrip v ∈ radiusOneCode n := by
  classical
  unfold allCode liftedCode
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simpa only [cubeStrip_lift] using hu
  · intro h
    have hp : cubeParity v = 0 ∨ cubeParity v = 1 := by
      exact (zmodTwo_same_or_add_one 0 (cubeParity v)).imp id (by simp)
    rcases hp with hp | hp
    · exact Or.inl ⟨cubeStrip v, h, hp ▸ cubeLift_strip v⟩
    · exact Or.inr ⟨cubeStrip v, h, hp ▸ cubeLift_strip v⟩

theorem allCode_card (n : ℕ) : (allCode n).card = 2 * 2 ^ (2 ^ n - n) := by
  classical
  have hd : Disjoint (liftedCode n 0) (liftedCode n 1) := by
    apply Finset.disjoint_left.mpr
    intro v h0 h1
    exact (by decide : (0 : ZMod 2) ≠ 1) ((liftedCode_parity h0).symm.trans (liftedCode_parity h1))
  rw [allCode, Finset.card_union_of_disjoint hd, liftedCode_card, liftedCode_card, two_mul]

theorem allCode_dominates (n : ℕ) (v : CubeVertex (2 ^ n + 1)) :
    ∃ u ∈ allCode n, cubeAdjacent v u := by
  obtain ⟨w, hw, hball⟩ := code_covers n (cubeStrip v)
  let u := cubeLift (cubeParity v + 1) w
  refine ⟨u, ?_, ?_⟩
  · exact mem_allCode_iff.mpr (by simpa [u] using hw)
  · apply adjacent_of_strip_mem_closedBall
    · simp [u]
    · simpa [u] using hball

def goodCubeColoring {d : ℕ} {Color : Type*} (color : CubeVertex d → Color) : Prop :=
  Function.Surjective color ∧
  (∀ u v, cubeAdjacent u v → color u ≠ color v) ∧
  (∀ u, ∃ c, ∀ v, color v = c → cubeAdjacent u v)

noncomputable def codeColor (n : ℕ) (v : CubeVertex (2 ^ n + 1)) : (allCode n : Type) ⊕ ZMod 2 := by
  classical
  exact if h : v ∈ allCode n then Sum.inl ⟨v, h⟩ else Sum.inr (cubeParity v)

theorem codeColor_good (n : ℕ) (hn : 2 ≤ n) : goodCubeColoring (codeColor n) := by
  classical
  constructor
  · intro c
    rcases c with u | p
    · exact ⟨u.1, by simp [codeColor, u.2]⟩
    · have hpow : 2 ^ n - n < 2 ^ n := by
        have : n < 2 ^ n := Nat.lt_two_pow_self
        omega
      have hcard : (radiusOneCode n).card < Fintype.card (CubeVertex (2 ^ n)) := by
        rw [code_card]
        have hc : Fintype.card (CubeVertex (2 ^ n)) = 2 ^ (2 ^ n) := by simp [CubeVertex]
        rw [hc]
        exact Nat.pow_lt_pow_right (by decide) hpow
      obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := radiusOneCode n)
        (t := Finset.univ) (by simpa using hcard)
      let u := cubeLift p v
      have hu : u ∉ allCode n := by simpa [mem_allCode_iff, u] using hv
      refine ⟨u, ?_⟩
      simp [codeColor, hu, u]
  constructor
  · intro u v hadj h
    by_cases hu : u ∈ allCode n <;> by_cases hv : v ∈ allCode n
    · simp [codeColor, hu, hv] at h
      exact cubeAdjacent_ne hadj h
    · simp [codeColor, hu, hv] at h
    · simp [codeColor, hu, hv] at h
    · simp [codeColor, hu, hv] at h
      exact cubeAdjacent_parity_ne hadj h.symm
  · intro v
    obtain ⟨u, hu, ha⟩ := allCode_dominates n v
    refine ⟨Sum.inl ⟨u, hu⟩, ?_⟩
    intro w hw
    by_cases h : w ∈ allCode n
    · simp [codeColor, h] at hw
      rwa [hw]
    · simp [codeColor, h] at hw

theorem upper_coloring (n : ℕ) (hn : 2 ≤ n) :
    ∃ color : CubeVertex (2 ^ n + 1) → Fin (2 ^ (2 ^ n - n + 1) + 2), goodCubeColoring color := by
  classical
  let e : (allCode n : Type) ⊕ ZMod 2 ≃ Fin (2 ^ (2 ^ n - n + 1) + 2) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_sum, Fintype.card_coe, allCode_card, ZMod.card, Fintype.card_fin, pow_succ]
      omega)
  obtain ⟨hs, hp, hd⟩ := codeColor_good n hn
  refine ⟨e ∘ codeColor n, e.surjective.comp hs, ?_, ?_⟩
  · intro u v huv heq
    exact hp u v huv (e.injective heq)
  · intro u
    obtain ⟨c, hc⟩ := hd u
    exact ⟨e c, fun v hv => hc v (e.injective hv)⟩




def CubeIndependent {d : ℕ} (S : Finset (CubeVertex d)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ cubeAdjacent u v

theorem cubeIndependent_flip_disjoint {d : ℕ} {S : Finset (CubeVertex d)}
    (hS : CubeIndependent S) (i : Fin d) :
    Disjoint S (S.image fun u => flipBit u i) := by
  classical
  refine Finset.disjoint_left.mpr (fun u hu hflip => ?_)
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hflip
  exact hS v hv (flipBit v i) hu (cubeAdjacent_iff_flip.mpr ⟨i, rfl⟩)

theorem cubeIndependent_card {m : ℕ} {S : Finset (CubeVertex (m + 1))}
    (hS : CubeIndependent S) : S.card ≤ 2 ^ m := by
  classical
  let i : Fin (m + 1) := Fin.last m
  have h := Finset.card_le_univ (S ∪ S.image fun u => flipBit u i)
  rw [Finset.card_union_of_disjoint (cubeIndependent_flip_disjoint hS i),
    Finset.card_image_of_injective _ (fun u v huv => by
      simpa [flipBit_twice] using congrArg (fun w => flipBit w i) huv)] at h
  have hc : Fintype.card (CubeVertex (m + 1)) = 2 ^ m * 2 := by
    simp [CubeVertex, pow_succ]
  rw [hc] at h
  omega

theorem cubeIndependent_flip_mem_of_max {m : ℕ} {S : Finset (CubeVertex (m + 1))}
    (hS : CubeIndependent S) (hm : S.card = 2 ^ m) (u : CubeVertex (m + 1))
    (i : Fin (m + 1)) : flipBit u i ∈ S ↔ u ∉ S := by
  classical
  have hcard : (S ∪ S.image fun v => flipBit v i).card =
      Fintype.card (CubeVertex (m + 1)) := by
    rw [Finset.card_union_of_disjoint (cubeIndependent_flip_disjoint hS i),
      Finset.card_image_of_injective _ (fun a b hab => by
        simpa [flipBit_twice] using congrArg (fun w => flipBit w i) hab), hm]
    simp [CubeVertex, pow_succ, two_mul, Nat.mul_comm]
  have hall := Finset.eq_univ_of_card _ hcard
  have hu : u ∈ S ∪ S.image (fun v => flipBit v i) := by rw [hall]; exact Finset.mem_univ _
  constructor
  · exact fun hflip h => hS _ h _ hflip (cubeAdjacent_iff_flip.mpr ⟨i, rfl⟩)
  · intro h
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp ((Finset.mem_union.mp hu).resolve_left h)
    have h' := congrArg (fun w => flipBit w i) he
    rw [flipBit_twice] at h'
    exact h' ▸ hv

theorem cube_flip_induction {d : ℕ} (P : CubeVertex d → Prop) (u : CubeVertex d)
    (hu : P u) (hflip : ∀ v i, P v → P (flipBit v i)) : ∀ v, P v := by
  classical
  intro v
  let fill (s : Finset (Fin d)) : CubeVertex d := fun i => if i ∈ s then v i else u i
  have hs (s : Finset (Fin d)) : P (fill s) := by
    induction s using Finset.induction_on with
    | empty => simpa [fill] using hu
    | insert i s hi ih =>
      by_cases h : v i = u i
      · have hf : fill (insert i s) = fill s := by
          funext j
          by_cases hj : j = i
          · subst j; simp [fill, hi, h]
          · simp [fill, hj]
        exact hf ▸ ih
      · have hf : fill (insert i s) = flipBit (fill s) i := by
          funext j
          by_cases hj : j = i
          · subst j
            have hb : v i = !(u i) := by
              cases hv : v i <;> cases hu' : u i <;> simp_all
            simp [fill, flipBit, hi, hb]
          · simp [fill, flipBit, hj]
        rw [hf]
        exact hflip _ _ ih
  simpa [fill] using hs Finset.univ

theorem cubeIndependent_max_uniform {m : ℕ} {S : Finset (CubeVertex (m + 1))}
    (hS : CubeIndependent S) (hm : S.card = 2 ^ m) {u v : CubeVertex (m + 1)}
    (hu : u ∈ S) (hv : v ∈ S) : cubeParity u = cubeParity v := by
  have h (w : CubeVertex (m + 1)) : w ∈ S ↔ cubeParity w = cubeParity u := by
    apply cube_flip_induction (fun w => w ∈ S ↔ cubeParity w = cubeParity u) u
    · simp [hu]
    · intro w i hw
      rw [cubeIndependent_flip_mem_of_max hS hm, cubeParity_flip, hw]
      rcases zmodTwo_same_or_add_one (cubeParity w) (cubeParity u) with h | h
      · simp [h]
      · have hn := add_one_ne_self_zmodTwo (cubeParity w)
        simp [h, Ne.symm hn]
  exact ((h v).mp hv).symm



noncomputable def colorClass {d k : ℕ} (color : CubeVertex d → Fin k) (c : Fin k) :
    Finset (CubeVertex d) := by
  classical
  exact Finset.univ.filter fun v => color v = c

@[simp] theorem mem_colorClass {d k : ℕ} {color : CubeVertex d → Fin k} {c : Fin k}
    {v : CubeVertex d} : v ∈ colorClass color c ↔ color v = c := by
  classical
  simp [colorClass]

noncomputable def commonNeighbors {d : ℕ} (S : Finset (CubeVertex d)) :
    Finset (CubeVertex d) := by
  classical
  exact Finset.univ.filter fun v => ∀ u ∈ S, cubeAdjacent v u

@[simp] theorem mem_commonNeighbors {d : ℕ} {S : Finset (CubeVertex d)} {v : CubeVertex d} :
    v ∈ commonNeighbors S ↔ ∀ u ∈ S, cubeAdjacent v u := by
  classical
  simp [commonNeighbors]

theorem commonNeighbors_subset_inter {d : ℕ} {S : Finset (CubeVertex d)}
    {u v : CubeVertex d} (hu : u ∈ S) (hv : v ∈ S) :
    commonNeighbors S ⊆ openNeighbors u ∩ openNeighbors v := by
  classical
  intro w hw
  have h := mem_commonNeighbors.mp hw
  exact Finset.mem_inter.mpr
    ⟨mem_openNeighbors.mpr (cubeAdjacent_symm (h _ hu)),
      mem_openNeighbors.mpr (cubeAdjacent_symm (h _ hv))⟩

theorem class_neighbor_capacity {d : ℕ} (hd : 3 ≤ d) {S : Finset (CubeVertex d)}
    (hS : S.Nonempty) (hC : (commonNeighbors S).Nonempty) :
    S.card + (commonNeighbors S).card ≤ d + 1 := by
  classical
  obtain ⟨w, hw⟩ := hC
  have hsd : S.card ≤ d := by
    calc
      S.card ≤ (openNeighbors w).card := Finset.card_le_card (fun u hu =>
        mem_openNeighbors.mpr (mem_commonNeighbors.mp hw u hu))
      _ = d := card_openNeighbors w
  have hpos := Finset.card_pos.mpr hS
  by_cases h₁ : S.card = 1
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h₁
    have hsub : commonNeighbors ({u} : Finset _) ⊆ openNeighbors u := by
      intro v hv
      exact mem_openNeighbors.mpr (cubeAdjacent_symm (mem_commonNeighbors.mp hv u (by simp)))
    have h := Finset.card_le_card hsub
    rw [card_openNeighbors] at h
    simp only [Finset.card_singleton]
    omega
  · obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hc := (Finset.card_le_card (commonNeighbors_subset_inter hu hv)).trans
      (by rcases card_inter_neighbors huv with h | h <;> omega : _ ≤ 2)
    by_cases h₂ : S.card = 2
    · omega
    · have hle : (commonNeighbors S).card ≤ 1 := by
        by_contra! hn
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hn
        have hsub : S ⊆ openNeighbors a ∩ openNeighbors b := by
          intro x hx
          exact Finset.mem_inter.mpr
            ⟨mem_openNeighbors.mpr (mem_commonNeighbors.mp ha x hx),
              mem_openNeighbors.mpr (mem_commonNeighbors.mp hb x hx)⟩
        have := (Finset.card_le_card hsub).trans (by rcases card_inter_neighbors hab with h | h <;> omega : _ ≤ 2)
        omega
      omega

noncomputable def usefulColors {d k : ℕ} (color : CubeVertex d → Fin k) (p : ZMod 2) :
    Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun c =>
    (colorClass color c).Nonempty ∧ (commonNeighbors (colorClass color c)).Nonempty ∧
      ∀ u ∈ colorClass color c, cubeParity u = p

theorem mem_usefulColors {d k : ℕ} {color : CubeVertex d → Fin k} {p : ZMod 2} {c : Fin k} :
    c ∈ usefulColors color p ↔
      (colorClass color c).Nonempty ∧ (commonNeighbors (colorClass color c)).Nonempty ∧
        ∀ u ∈ colorClass color c, cubeParity u = p := by
  classical
  simp [usefulColors]

theorem goodColor_cover {d k : ℕ} {color : CubeVertex d → Fin k}
    (h : goodCubeColoring color) {p : ZMod 2} {v : CubeVertex d} (hv : cubeParity v = p + 1) :
    ∃ c ∈ usefulColors color p, v ∈ commonNeighbors (colorClass color c) := by
  obtain ⟨c, hc⟩ := h.2.2 v
  obtain ⟨x, hx⟩ := h.1 c
  have hcv : v ∈ commonNeighbors (colorClass color c) :=
    mem_commonNeighbors.mpr fun u hu => hc u (mem_colorClass.mp hu)
  refine ⟨c, mem_usefulColors.mpr ⟨⟨x, mem_colorClass.mpr hx⟩, ⟨v, hcv⟩, ?_⟩, hcv⟩
  intro u hu
  have ha := cubeAdjacent_parity (mem_commonNeighbors.mp hcv u hu)
  rw [hv, add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero] at ha
  exact ha

theorem usefulColors_lower (n k : ℕ) (hn : 2 ≤ n) {color : CubeVertex (2 ^ n + 1) → Fin k}
    (h : goodCubeColoring color) (p : ZMod 2) :
    2 ^ (2 ^ n - n) ≤ (usefulColors color p).card := by
  classical
  let colors := usefulColors color p
  let rep (c : Fin k) : CubeVertex (2 ^ n + 1) := Classical.choose (h.1 c)
  have hrep (c : Fin k) : rep c ∈ colorClass color c :=
    mem_colorClass.mpr (Classical.choose_spec (h.1 c))
  have hc := oneSide_lower n hn (p := p) (colors.image rep) (fun v hv => by
    obtain ⟨c, hc, hv'⟩ := goodColor_cover h hv
    exact ⟨rep c, Finset.mem_image_of_mem _ hc, mem_commonNeighbors.mp hv' _ (hrep c)⟩)
  exact hc.trans Finset.card_image_le

noncomputable def usedVertices {d k : ℕ} (color : CubeVertex d → Fin k) (p : ZMod 2) :
    Finset (CubeVertex d) := by
  classical
  exact (usefulColors color p).biUnion (colorClass color)

@[simp] theorem mem_usedVertices {d k : ℕ} {color : CubeVertex d → Fin k} {p : ZMod 2}
    {v : CubeVertex d} : v ∈ usedVertices color p ↔ color v ∈ usefulColors color p := by
  classical
  simp [usedVertices]

theorem usedVertices_subset {m k : ℕ} (color : CubeVertex (m + 1) → Fin k) (p : ZMod 2) :
    usedVertices color p ⊆ parityVertices m p := by
  intro v hv
  exact mem_parityVertices.mpr ((mem_usefulColors.mp (mem_usedVertices.mp hv)).2.2 v (by simp))

theorem usedVertices_card_sum {d k : ℕ} (color : CubeVertex d → Fin k) (p : ZMod 2) :
    (usedVertices color p).card = ∑ c ∈ usefulColors color p, (colorClass color c).card := by
  classical
  unfold usedVertices
  apply Finset.card_biUnion
  intro c _ c' _ hne
  exact Finset.disjoint_left.mpr fun v hv hv' =>
    hne ((mem_colorClass.mp hv).symm.trans (mem_colorClass.mp hv'))

theorem usefulColors_capacity {m k : ℕ} (hm : 3 ≤ m + 1)
    {color : CubeVertex (m + 1) → Fin k} (h : goodCubeColoring color) (p : ZMod 2) :
    2 ^ m + (usedVertices color p).card ≤ (usefulColors color p).card * (m + 2) := by
  classical
  let colors := usefulColors color p
  have hsub : parityVertices m (p + 1) ⊆
      colors.biUnion (fun c => commonNeighbors (colorClass color c)) := by
    intro v hv
    obtain ⟨c, hc, hv'⟩ := goodColor_cover h (mem_parityVertices.mp hv)
    exact Finset.mem_biUnion.mpr ⟨c, hc, hv'⟩
  have hcover := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  rw [parityVertices_card] at hcover
  rw [usedVertices_card_sum]
  calc
    _ ≤ (∑ c ∈ colors, (commonNeighbors (colorClass color c)).card) +
        ∑ c ∈ colors, (colorClass color c).card := Nat.add_le_add_right hcover _
    _ = ∑ c ∈ colors, ((colorClass color c).card +
        (commonNeighbors (colorClass color c)).card) := by rw [Finset.sum_add_distrib, add_comm]
    _ ≤ ∑ _c ∈ colors, (m + 1 + 1) := by
      apply Finset.sum_le_sum
      intro c hc
      obtain ⟨hc₁, hc₂, _⟩ := mem_usefulColors.mp hc
      exact class_neighbor_capacity hm hc₁ hc₂
    _ = _ := by simp [colors, Nat.add_assoc]


theorem usefulColors_disjoint {d k : ℕ} (color : CubeVertex d → Fin k) :
    Disjoint (usefulColors color 0) (usefulColors color 1) := by
  classical
  refine Finset.disjoint_left.mpr (fun c hc hc' => ?_)
  obtain ⟨⟨v, hv⟩, _, hp⟩ := mem_usefulColors.mp hc
  exact (by decide : (0 : ZMod 2) ≠ 1) ((hp v hv).symm.trans ((mem_usefulColors.mp hc').2.2 v hv))

noncomputable def badColors {d k : ℕ} (color : CubeVertex d → Fin k) : Finset (Fin k) :=
  Finset.univ \ (usefulColors color 0 ∪ usefulColors color 1)

theorem mem_badColors {d k : ℕ} {color : CubeVertex d → Fin k} {c : Fin k} :
    c ∈ badColors color ↔ c ∉ usefulColors color 0 ∧ c ∉ usefulColors color 1 := by
  simp [badColors, not_or]

theorem color_count {d k : ℕ} (color : CubeVertex d → Fin k) :
    (usefulColors color 0).card + (usefulColors color 1).card + (badColors color).card = k := by
  classical
  rw [badColors, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_union_of_disjoint (usefulColors_disjoint color), Finset.card_univ, Fintype.card_fin]
  have h := Finset.card_le_univ (usefulColors color 0 ∪ usefulColors color 1)
  rw [Finset.card_union_of_disjoint (usefulColors_disjoint color), Fintype.card_fin] at h
  omega

theorem color_useful_parity {d k : ℕ} {color : CubeVertex d → Fin k} {p : ZMod 2}
    {v : CubeVertex d} (h : color v ∈ usefulColors color p) : cubeParity v = p :=
  (mem_usefulColors.mp h).2.2 _ (by simp)

theorem usedVertices_full_of_no_bad {m k : ℕ} {color : CubeVertex (m + 1) → Fin k}
    (h : (badColors color).card = 0) (p : ZMod 2) :
    usedVertices color p = parityVertices m p := by
  apply Finset.Subset.antisymm (usedVertices_subset color p)
  intro v hv
  have hp := mem_parityVertices.mp hv
  have hgood : color v ∈ usefulColors color 0 ∨ color v ∈ usefulColors color 1 := by
    by_contra! hn
    have hc := mem_badColors.mpr hn
    rw [Finset.card_eq_zero.mp h] at hc
    exact Finset.notMem_empty _ hc
  rcases hgood with h0 | h1
  · rw [← hp, color_useful_parity h0]
    exact mem_usedVertices.mpr h0
  · rw [← hp, color_useful_parity h1]
    exact mem_usedVertices.mpr h1

noncomputable def remainingVertices {m k : ℕ} (color : CubeVertex (m + 1) → Fin k) (p : ZMod 2) :
    Finset (CubeVertex (m + 1)) :=
  parityVertices m p \ usedVertices color p

theorem remainingVertices_card {m k : ℕ} (color : CubeVertex (m + 1) → Fin k) (p : ZMod 2) :
    (remainingVertices color p).card = 2 ^ m - (usedVertices color p).card := by
  rw [remainingVertices, Finset.card_sdiff_of_subset (usedVertices_subset color p),
    parityVertices_card]

theorem remainingVertices_parity {m k : ℕ} {color : CubeVertex (m + 1) → Fin k} {p : ZMod 2}
    {v : CubeVertex (m + 1)} (hv : v ∈ remainingVertices color p) : cubeParity v = p :=
  mem_parityVertices.mp (Finset.mem_sdiff.mp hv).1

theorem remainingVertices_bad {m k : ℕ} {color : CubeVertex (m + 1) → Fin k}
    {p : ZMod 2} {v : CubeVertex (m + 1)} (hv : v ∈ remainingVertices color p) :
    color v ∈ badColors color := by
  have hp := remainingVertices_parity hv
  have hn : color v ∉ usefulColors color p :=
    fun h => (Finset.mem_sdiff.mp hv).2 (mem_usedVertices.mpr h)
  exact mem_badColors.mpr ⟨fun h => hn ((hp.symm.trans (color_useful_parity h)).symm ▸ h),
    fun h => hn ((hp.symm.trans (color_useful_parity h)).symm ▸ h)⟩

theorem remainingVertices_union_card {m k : ℕ} (color : CubeVertex (m + 1) → Fin k) :
    ((remainingVertices color 0) ∪ (remainingVertices color 1)).card =
      (2 ^ m - (usedVertices color 0).card) + (2 ^ m - (usedVertices color 1).card) := by
  classical
  have hd : Disjoint (remainingVertices color 0) (remainingVertices color 1) :=
    Finset.disjoint_left.mpr fun v hv hv' => (by decide : (0 : ZMod 2) ≠ 1)
      ((remainingVertices_parity hv).symm.trans (remainingVertices_parity hv'))
  rw [Finset.card_union_of_disjoint hd, remainingVertices_card, remainingVertices_card]

theorem remainingVertices_independent {m k : ℕ} {color : CubeVertex (m + 1) → Fin k}
    (h : goodCubeColoring color) (hb : (badColors color).card = 1) :
    CubeIndependent (remainingVertices color 0 ∪ remainingVertices color 1) := by
  classical
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hb
  have hcolor (v : CubeVertex (m + 1))
      (hv : v ∈ remainingVertices color 0 ∪ remainingVertices color 1) : color v = c := by
    have hm := (Finset.mem_union.mp hv).elim remainingVertices_bad remainingVertices_bad
    rwa [hc, Finset.mem_singleton] at hm
  intro u hu v hv huv
  exact h.2.1 u v huv ((hcolor u hu).trans (hcolor v hv).symm)

theorem lower_coloring (n k : ℕ) (hn : 2 ≤ n) {color : CubeVertex (2 ^ n + 1) → Fin k}
    (h : goodCubeColoring color) : 2 ^ (2 ^ n - n + 1) + 2 ≤ k := by
  classical
  have hm : 4 ≤ (2 : ℕ) ^ n := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn
  let m : ℕ := 2 ^ n
  let G : ℕ := 2 ^ (2 ^ n - n)
  let L := (usefulColors color 0).card
  let R := (usefulColors color 1).card
  let B := (badColors color).card
  let UL := (usedVertices color 0).card
  let UR := (usedVertices color 1).card
  change 4 ≤ m at hm
  rw [pow_succ]
  change G * 2 + 2 ≤ k
  by_contra! hsmall
  have htotal : L + R + B = k := color_count color
  have hsize : 2 ^ m = G * m := (pow_sub_mul n).symm
  have hG : 0 < G := by dsimp [G]; positivity
  have hL : G ≤ L := usefulColors_lower n k hn h 0
  have hR : G ≤ R := usefulColors_lower n k hn h 1
  have hUL : UL ≤ 2 ^ m := by
    simpa [UL, parityVertices_card] using Finset.card_le_card (usedVertices_subset color 0)
  have hUR : UR ≤ 2 ^ m := by
    simpa [UR, parityVertices_card] using Finset.card_le_card (usedVertices_subset color 1)
  have hCapL : 2 ^ m + UL ≤ L * (m + 1 + 1) :=
    usefulColors_capacity (by omega) h 0
  have hCapR : 2 ^ m + UR ≤ R * (m + 1 + 1) :=
    usefulColors_capacity (by omega) h 1
  let rest := remainingVertices color 0 ∪ remainingVertices color 1
  have hrest : rest.card = (2 ^ m - UL) + (2 ^ m - UR) :=
    remainingVertices_union_card color
  have hOne : B = 1 → CubeIndependent rest :=
    remainingVertices_independent h
  have hstrict (hb : B = 1) (hd : m + 1 = 5) : (2 ^ m - UL) + (2 ^ m - UR) < 2 ^ m := by
    have hle := cubeIndependent_card (hOne hb)
    rw [hrest] at hle
    have hLeft : L = G := by omega
    have hRight : R = G := by omega
    have hm4 : m = 4 := by omega
    rw [hLeft, hsize, hm4] at hCapL
    rw [hRight, hsize, hm4] at hCapR
    have hFour : 2 ^ m = 4 * G := by rw [hsize, hm4, Nat.mul_comm]
    have hcL : 0 < (remainingVertices color 0).card := by
      rw [remainingVertices_card]
      change 0 < 2 ^ m - UL
      omega
    have hcR : 0 < (remainingVertices color 1).card := by
      rw [remainingVertices_card]
      change 0 < 2 ^ m - UR
      omega
    by_contra! hge
    have heq : rest.card = 2 ^ m := hrest.trans (Nat.le_antisymm hle hge)
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hcL
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hcR
    have hp := cubeIndependent_max_uniform (hOne hb) heq
      (Finset.mem_union_left _ hu) (Finset.mem_union_right _ hv)
    rw [remainingVertices_parity hu, remainingVertices_parity hv] at hp
    exact (by decide : (0 : ZMod 2) ≠ 1) hp
  have hfinal := totalDominator_class_count (m + 1) (2 ^ m) G L R B UL UR (by omega) hG
    (by simpa using hsize) hL hR hUL hUR hCapL hCapR
    (fun hb => by
      change (usedVertices color 0).card = 2 ^ m ∧ (usedVertices color 1).card = 2 ^ m
      rw [usedVertices_full_of_no_bad hb, usedVertices_full_of_no_bad hb,
        parityVertices_card, parityVertices_card]
      exact ⟨rfl, rfl⟩)
    (fun hb => by
      rw [← hrest]
      exact cubeIndependent_card (hOne hb))
    hstrict
  omega
