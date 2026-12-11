module

public import TopComb.MW.GenPos.ZigZag

@[expose] public section

/-!
# The zig-zag data of the push-off annulus (for `PushOffStmt 1`)

The polygon `U` has vertices `W i` at the parameters `θ i` (`i < N`) and edge midpoints `m i` at
the parameters `μ i`. Each vertex `W i` carries a *sector*: the cone from `W i` over the polygon
`m (i - 1) = H i 0, H i 1, …, H i R, H i (R + 1) = m i` (at barycentric level `1/2`), and each
edge carries a *bridge*: the two triangles `[m i, H i R, p i]`, `[m i, p i, H (i + 1) 1]`.

The cross-edges are listed by blocks of `B = R + 3` (`TopComb.MW.PushOne.Blocks.toData`): in block `i`,
* `k = 0, …, R - 1`: from `(θ i, 0) ↦ W i` to `(x i (k + 1), 1) ↦ H i (k + 1)` (the fan of the
  sector `i`);
* `k = R`: from `(μ i, 0) ↦ m i` to `(x i R, 1) ↦ H i R`;
* `k = R + 1`: from `(μ i, 0) ↦ m i` to `(μ i, 1) ↦ p i`;
* `k = R + 2`: from `(μ i, 0) ↦ m i` to `(θ (i + 1), 1) ↦ H (i + 1) 1`.

So the triangles of block `i` are the sector triangles `Sec i 1, …, Sec i R`, the two bridge
triangles, and `Sec (i + 1) 0`.
-/

noncomputable section

open Set

namespace TopComb.MW

namespace PushOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The data of the annulus, before the zig-zag bookkeeping. -/
structure Blocks (E : Type*) where
  /-- Number of polygon vertices. -/
  N : ℕ
  /-- Number of inner points of each sector polygon. -/
  R : ℕ
  /-- Parameters of the polygon vertices. -/
  θ : ℕ → ℝ
  /-- Polygon vertices (periodic). -/
  W : ℕ → E
  /-- Sector polygons at level `1/2`. -/
  H : ℕ → ℕ → E
  /-- Middle points of the bridges. -/
  p : ℕ → E

namespace Blocks

variable (D : Blocks E)

/-- Block length. -/
def B : ℕ := D.R + 3

/-- Edge midpoint parameter. -/
def μ (i : ℕ) : ℝ := (D.θ i + D.θ (i + 1)) / 2

/-- Top parameter of the fan point `r` of the sector `i`. -/
def x (i r : ℕ) : ℝ := D.θ i + ((r : ℝ) - 1) / D.R * (D.μ i - D.θ i)

/-- Edge midpoint. -/
def m (i : ℕ) : E := AffineMap.lineMap (D.W i) (D.W (i + 1)) (1 / 2 : ℝ)

/-- The bottom position of the cross-edge `(i, k)`. -/
def bb (i k : ℕ) : ℝ := if k + 1 ≤ D.R then D.θ i else D.μ i

/-- The top position of the cross-edge `(i, k)`. -/
def cc (i k : ℕ) : ℝ :=
  if k + 1 ≤ D.R then D.x i (k + 1) else if k = D.R then D.x i D.R else if k = D.R + 1 then D.μ i
    else D.θ (i + 1)

/-- The bottom value of the cross-edge `(i, k)`. -/
def ff (i k : ℕ) : E := if k + 1 ≤ D.R then D.W i else D.m i

/-- The top value of the cross-edge `(i, k)`. -/
def gg (i k : ℕ) : E :=
  if k + 1 ≤ D.R then D.H i (k + 1) else if k = D.R then D.H i D.R else if k = D.R + 1 then D.p i
    else D.H (i + 1) 1

/-- The zig-zag data. -/
def toData : ZigZag.Data E where
  b ℓ := D.bb (ℓ / D.B) (ℓ % D.B)
  c ℓ := D.cc (ℓ / D.B) (ℓ % D.B)
  f ℓ := D.ff (ℓ / D.B) (ℓ % D.B)
  g ℓ := D.gg (ℓ / D.B) (ℓ % D.B)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem div_mod_blk {i k : ℕ} (hk : k < D.B) : (i * D.B + k) / D.B = i ∧ (i * D.B + k) % D.B = k := by
  have hB : 0 < D.B := by unfold B; omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hk, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

theorem toData_b {i k : ℕ} (hk : k < D.B) : D.toData.b (i * D.B + k) = D.bb i k := by
  simp only [toData, D.div_mod_blk hk]
theorem toData_c {i k : ℕ} (hk : k < D.B) : D.toData.c (i * D.B + k) = D.cc i k := by
  simp only [toData, D.div_mod_blk hk]
theorem toData_f {i k : ℕ} (hk : k < D.B) : D.toData.f (i * D.B + k) = D.ff i k := by
  simp only [toData, D.div_mod_blk hk]
theorem toData_g {i k : ℕ} (hk : k < D.B) : D.toData.g (i * D.B + k) = D.gg i k := by
  simp only [toData, D.div_mod_blk hk]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Every index decomposes into block and position. -/
theorem exists_blk (ℓ : ℕ) : ∃ i k, k < D.B ∧ ℓ = i * D.B + k := by
  have hB : 0 < D.B := by unfold B; omega
  exact ⟨ℓ / D.B, ℓ % D.B, Nat.mod_lt _ hB, by rw [mul_comm, Nat.div_add_mod]⟩

variable {D}

/-- The parameter conditions: strictly increasing vertex parameters, `R ≥ 2`. -/
structure Params (D : Blocks E) : Prop where
  hR : 2 ≤ D.R
  mono : ∀ i < D.N, D.θ i < D.θ (i + 1)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Params.θ_lt_μ (hP : D.Params) {i : ℕ} (hi : i < D.N) : D.θ i < D.μ i := by
  have := hP.mono i hi; unfold μ; linarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Params.μ_lt_θ (hP : D.Params) {i : ℕ} (hi : i < D.N) : D.μ i < D.θ (i + 1) := by
  have := hP.mono i hi; unfold μ; linarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Params.x_lt_x (hP : D.Params) {i r : ℕ} (hi : i < D.N) :
    D.x i r < D.x i (r + 1) := by
  have h1 := hP.θ_lt_μ hi
  have hR : (0 : ℝ) < D.R := by have := hP.hR; positivity
  unfold x
  push_cast
  have : ((r : ℝ) - 1) / D.R < ((r : ℝ) + 1 - 1) / D.R :=
    div_lt_div_of_pos_right (by linarith) hR
  nlinarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Params.x_R_lt_μ (hP : D.Params) {i : ℕ} (hi : i < D.N) : D.x i D.R < D.μ i := by
  have h1 := hP.θ_lt_μ hi
  have hR : (0 : ℝ) < D.R := by have := hP.hR; positivity
  unfold x
  have : ((D.R : ℝ) - 1) / D.R < 1 := by rw [div_lt_one hR]; linarith
  nlinarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem x_one (i : ℕ) : D.x i 1 = D.θ i := by simp [x]

section Regimes

variable (D)

theorem regA {i k : ℕ} (h : k + 1 ≤ D.R) :
    D.bb i k = D.θ i ∧ D.cc i k = D.x i (k + 1) ∧ D.ff i k = D.W i ∧ D.gg i k = D.H i (k + 1) := by
  simp only [bb, cc, ff, gg, h, ↓reduceIte, and_self]

theorem regB {i : ℕ} :
    D.bb i D.R = D.μ i ∧ D.cc i D.R = D.x i D.R ∧ D.ff i D.R = D.m i ∧ D.gg i D.R = D.H i D.R := by
  have h : ¬ (D.R + 1 ≤ D.R) := by omega
  simp only [bb, cc, ff, gg, h, ↓reduceIte, and_self]

theorem regC {i : ℕ} :
    D.bb i (D.R + 1) = D.μ i ∧ D.cc i (D.R + 1) = D.μ i ∧ D.ff i (D.R + 1) = D.m i ∧
      D.gg i (D.R + 1) = D.p i := by
  have h : ¬ (D.R + 1 + 1 ≤ D.R) := by omega
  have h' : D.R + 1 ≠ D.R := by omega
  simp only [bb, cc, ff, gg, h, h', ↓reduceIte, and_self]

theorem regD {i : ℕ} :
    D.bb i (D.R + 2) = D.μ i ∧ D.cc i (D.R + 2) = D.θ (i + 1) ∧ D.ff i (D.R + 2) = D.m i ∧
      D.gg i (D.R + 2) = D.H (i + 1) 1 := by
  have h : ¬ (D.R + 2 + 1 ≤ D.R) := by omega
  have h' : D.R + 2 ≠ D.R := by omega
  have h'' : D.R + 2 ≠ D.R + 1 := by omega
  simp only [bb, cc, ff, gg, h, h', h'', ↓reduceIte, and_self]

end Regimes

/-- **The steps are valid.** -/
theorem Params.step (hP : D.Params) {ℓ : ℕ} (hℓ : ℓ < D.N * D.B) : D.toData.Step ℓ := by
  have hR := hP.hR
  have hB : D.B = D.R + 3 := rfl
  obtain ⟨i, k, hk, rfl⟩ := D.exists_blk ℓ
  have hi : i < D.N := by
    by_contra h; push Not at h
    have := Nat.mul_le_mul_right D.B h
    omega
  unfold ZigZag.Data.Step
  rcases Nat.lt_or_ge (k + 1) D.B with hk1 | hk1
  · rw [show i * D.B + k + 1 = i * D.B + (k + 1) by ring, D.toData_b hk1, D.toData_b hk,
      D.toData_c hk1, D.toData_c hk, D.toData_f hk1, D.toData_f hk, D.toData_g hk1,
      D.toData_g hk]
    by_cases h1 : k + 1 + 1 ≤ D.R
    · obtain ⟨a1, a2, a3, a4⟩ := D.regA (i := i) h1
      obtain ⟨b1, b2, b3, b4⟩ := D.regA (i := i) (show k + 1 ≤ D.R by omega)
      rw [a1, a2, a3, b1, b2, b3]
      exact Or.inl ⟨rfl, rfl, hP.x_lt_x hi⟩
    by_cases h2 : k + 1 ≤ D.R
    · have hkR : k + 1 = D.R := by omega
      obtain ⟨b1, b2, b3, b4⟩ := D.regA (i := i) h2
      obtain ⟨a1, a2, a3, a4⟩ := D.regB (i := i)
      rw [hkR, a1, a2, a4, b1, b2, b4, ← hkR]
      exact Or.inr ⟨rfl, rfl, hP.θ_lt_μ hi⟩
    by_cases h3 : k = D.R
    · subst h3
      obtain ⟨a1, a2, a3, a4⟩ := D.regC (i := i)
      obtain ⟨b1, b2, b3, b4⟩ := D.regB (i := i)
      rw [a1, a2, a3, b1, b2, b3]
      exact Or.inl ⟨rfl, rfl, hP.x_R_lt_μ hi⟩
    by_cases h4 : k = D.R + 1
    · subst h4
      obtain ⟨a1, a2, a3, a4⟩ := D.regD (i := i)
      obtain ⟨b1, b2, b3, b4⟩ := D.regC (i := i)
      rw [show D.R + 1 + 1 = D.R + 2 by ring, a1, a2, a3, b1, b2, b3]
      exact Or.inl ⟨rfl, rfl, hP.μ_lt_θ hi⟩
    · omega
  · have hkB : k = D.R + 2 := by omega
    have hB1 : 0 < D.B := by omega
    rw [show i * D.B + k + 1 = (i + 1) * D.B + 0 by rw [hkB, hB]; ring,
      D.toData_b hB1, D.toData_b hk, D.toData_c hB1, D.toData_c hk, D.toData_g hB1, D.toData_g hk]
    obtain ⟨a1, a2, a3, a4⟩ := D.regA (i := i + 1) (k := 0) (by omega)
    obtain ⟨b1, b2, b3, b4⟩ := D.regD (i := i)
    rw [hkB, a1, a2, a4, b1, b2, b4, zero_add, x_one]
    exact Or.inr ⟨rfl, rfl, hP.μ_lt_θ hi⟩


/-! ### The image triangles -/

variable (D) in
/-- The sector triangle `r` of the vertex `j`. -/
def Sec (j r : ℕ) : Set E := convexHull ℝ {D.W j, D.H j r, D.H j (r + 1)}

variable (D) in
/-- The first bridge triangle of the edge `i`. -/
def Br0 (i : ℕ) : Set E := convexHull ℝ {D.m i, D.H i D.R, D.p i}

variable (D) in
/-- The second bridge triangle of the edge `i`. -/
def Br1 (i : ℕ) : Set E := convexHull ℝ {D.m i, D.p i, D.H (i + 1) 1}

/-- The sector polygons start and end at the edge midpoints. -/
structure Ends (D : Blocks E) : Prop where
  last : ∀ i, D.H i (D.R + 1) = D.m i
  first : ∀ i, D.H (i + 1) 0 = D.m i

theorem at_A {i k : ℕ} (hk : k + 1 ≤ D.R) : D.toData.b (i * D.B + k) = D.θ i ∧
    D.toData.c (i * D.B + k) = D.x i (k + 1) ∧ D.toData.f (i * D.B + k) = D.W i ∧
    D.toData.g (i * D.B + k) = D.H i (k + 1) := by
  have hkB : k < D.B := by unfold B; omega
  rw [D.toData_b hkB, D.toData_c hkB, D.toData_f hkB, D.toData_g hkB]
  exact D.regA hk

theorem at_B {i : ℕ} : D.toData.b (i * D.B + D.R) = D.μ i ∧
    D.toData.c (i * D.B + D.R) = D.x i D.R ∧ D.toData.f (i * D.B + D.R) = D.m i ∧
    D.toData.g (i * D.B + D.R) = D.H i D.R := by
  have hkB : D.R < D.B := by unfold B; omega
  rw [D.toData_b hkB, D.toData_c hkB, D.toData_f hkB, D.toData_g hkB]
  exact D.regB

theorem at_C {i : ℕ} : D.toData.b (i * D.B + (D.R + 1)) = D.μ i ∧
    D.toData.c (i * D.B + (D.R + 1)) = D.μ i ∧ D.toData.f (i * D.B + (D.R + 1)) = D.m i ∧
    D.toData.g (i * D.B + (D.R + 1)) = D.p i := by
  have hkB : D.R + 1 < D.B := by unfold B; omega
  rw [D.toData_b hkB, D.toData_c hkB, D.toData_f hkB, D.toData_g hkB]
  exact D.regC

theorem at_D {i : ℕ} : D.toData.b (i * D.B + (D.R + 2)) = D.μ i ∧
    D.toData.c (i * D.B + (D.R + 2)) = D.θ (i + 1) ∧ D.toData.f (i * D.B + (D.R + 2)) = D.m i ∧
    D.toData.g (i * D.B + (D.R + 2)) = D.H (i + 1) 1 := by
  have hkB : D.R + 2 < D.B := by unfold B; omega
  rw [D.toData_b hkB, D.toData_c hkB, D.toData_f hkB, D.toData_g hkB]
  exact D.regD

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem succ_D {i : ℕ} : i * D.B + (D.R + 2) + 1 = (i + 1) * D.B + 0 := by unfold B; ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem set4 {a b c : E} : ({a, b, a, c} : Set E) = {a, b, c} := by
  ext; simp only [mem_insert_iff, mem_singleton_iff]; tauto

theorem img_A (hE : D.Ends) {i k : ℕ} (hk : k + 1 ≤ D.R) :
    D.toData.img (i * D.B + k) = D.Sec i (k + 1) := by
  unfold ZigZag.Data.img Sec
  obtain ⟨-, -, f1, g1⟩ := D.at_A (i := i) hk
  rw [f1, g1, show i * D.B + k + 1 = i * D.B + (k + 1) by ring]
  by_cases h : k + 1 + 1 ≤ D.R
  · obtain ⟨-, -, f2, g2⟩ := D.at_A (i := i) h
    rw [f2, g2, set4]
  · have hk1 : k + 1 = D.R := by omega
    rw [hk1]
    obtain ⟨-, -, f2, g2⟩ := D.at_B (i := i)
    rw [f2, g2, ← hE.last i]
    congr 1; ext; simp only [mem_insert_iff, mem_singleton_iff]; tauto

theorem img_B {i : ℕ} : D.toData.img (i * D.B + D.R) = D.Br0 i := by
  unfold ZigZag.Data.img Br0
  obtain ⟨-, -, f1, g1⟩ := D.at_B (i := i)
  obtain ⟨-, -, f2, g2⟩ := D.at_C (i := i)
  rw [show i * D.B + D.R + 1 = i * D.B + (D.R + 1) by ring, f1, g1, f2, g2, set4]

theorem img_C {i : ℕ} : D.toData.img (i * D.B + (D.R + 1)) = D.Br1 i := by
  unfold ZigZag.Data.img Br1
  obtain ⟨-, -, f1, g1⟩ := D.at_C (i := i)
  obtain ⟨-, -, f2, g2⟩ := D.at_D (i := i)
  rw [show i * D.B + (D.R + 1) + 1 = i * D.B + (D.R + 2) by ring, f1, g1, f2, g2, set4]

theorem img_D (hP : D.Params) (hE : D.Ends) {i : ℕ} :
    D.toData.img (i * D.B + (D.R + 2)) = D.Sec (i + 1) 0 := by
  unfold ZigZag.Data.img Sec
  obtain ⟨-, -, f1, g1⟩ := D.at_D (i := i)
  obtain ⟨-, -, f2, g2⟩ := D.at_A (i := i + 1) (k := 0) (by have := hP.hR; omega)
  rw [succ_D, f1, g1, f2, g2, ← hE.first i]
  congr 1; ext; simp only [mem_insert_iff, mem_singleton_iff]; tauto


/-! ### The pair condition -/

open Classical in
/-- The six intersection facts of the image triangles (`P1`–`P6`), proved from the geometry. -/
structure Facts (D : Blocks E) : Prop where
  P1 : ∀ j r r', r < r' → r' ≤ D.R → D.Sec j r ∩ D.Sec j r' ⊆
    {D.W j} ∪ (if r' = r + 1 then segment ℝ (D.W j) (D.H j (r + 1)) else ∅)
  P2 : ∀ j j' r r', r ≤ D.R → r' ≤ D.R → D.W j ≠ D.W j' → D.Sec j r ∩ D.Sec j' r' ⊆
    (if D.W j' = D.W (j + 1) ∧ r = D.R ∧ r' = 0 then {D.m j} else ∅) ∪
      (if D.W j = D.W (j' + 1) ∧ r' = D.R ∧ r = 0 then {D.m j'} else ∅)
  P3 : ∀ i j r, r ≤ D.R → D.Sec j r ∩ D.Br0 i ⊆
    (if D.W j = D.W i then
      (if r = D.R then segment ℝ (D.m i) (D.H i D.R) else if r + 1 = D.R then {D.H i D.R} else ∅)
    else if D.W j = D.W (i + 1) ∧ r = 0 then {D.m i} else ∅)
  P4 : ∀ i j r, r ≤ D.R → D.Sec j r ∩ D.Br1 i ⊆
    (if D.W j = D.W (i + 1) then
      (if r = 0 then segment ℝ (D.m i) (D.H (i + 1) 1) else if r = 1 then {D.H (i + 1) 1} else ∅)
    else if D.W j = D.W i ∧ r = D.R then {D.m i} else ∅)
  P5 : ∀ i, D.Br0 i ∩ D.Br1 i ⊆ segment ℝ (D.m i) (D.p i)
  P6 : ∀ i i', D.W i ≠ D.W i' → (D.Br0 i ∪ D.Br1 i) ∩ (D.Br0 i' ∪ D.Br1 i') = ∅

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem mem_ite_empty {c : Prop} [Decidable c] {S : Set E} {y : E} :
    y ∈ (if c then S else ∅) ↔ c ∧ y ∈ S := by
  split_ifs with h <;> simp [h]

open Classical in
/-- **The pair condition of the zig-zag criterion** for the annulus data. -/
theorem pair (hP : D.Params) (hE : D.Ends) (hF : D.Facts) (hN : 3 ≤ D.N)
    (hWper : ∀ j, D.W (j + D.N) = D.W j) (hHper : ∀ j r, D.H (j + D.N) r = D.H j r)
    (hWinj : ∀ j j', j < D.N → j' < D.N → D.W j = D.W j' → j = j') :
    ∀ ℓ ℓ', ℓ < ℓ' → ℓ' < D.N * D.B →
      D.toData.img ℓ ∩ D.toData.img ℓ' ⊆ D.toData.CF (D.N * D.B) ℓ ℓ' := by
  have hR := hP.hR
  have hB : D.B = D.R + 3 := rfl
  have hWN : D.W D.N = D.W 0 := by simpa using hWper 0
  have hHN : ∀ r, D.H D.N r = D.H 0 r := fun r => by simpa using hHper 0 r
  have hWsucc : ∀ a b, a < D.N → b < D.N → D.W a = D.W (b + 1) → a = b + 1 ∨ (b + 1 = D.N ∧ a = 0) :=
    fun a b ha hb h => by
      rcases Nat.lt_or_ge (b + 1) D.N with h1 | h1
      · exact Or.inl (hWinj a (b + 1) ha h1 h)
      · have hbN : b + 1 = D.N := by omega
        rw [hbN, hWN] at h
        exact Or.inr ⟨hbN, hWinj a 0 ha (by omega) h⟩
  have hWsucc2 : ∀ a b, a < D.N → b < D.N → D.W (a + 1) = D.W (b + 1) → a = b := fun a b ha hb h => by
    rcases Nat.lt_or_ge (a + 1) D.N with h1 | h1
    · rcases hWsucc (a + 1) b h1 hb h with h2 | ⟨h2, h3⟩
      · omega
      · omega
    · have haN : a + 1 = D.N := by omega
      rw [haN, hWN] at h
      rcases hWsucc 0 b (by omega) hb h with h2 | ⟨h2, -⟩
      · omega
      · omega
  -- the closing cross-edge
  obtain ⟨bL, cL, fL, gL⟩ := D.at_A (i := D.N) (k := 0) (by omega)
  simp only [add_zero, zero_add, x_one] at bL cL fL gL
  intro ℓ ℓ' hlt hℓ' y ⟨hy, hy'⟩
  obtain ⟨i, k, hk, rfl⟩ := D.exists_blk ℓ
  obtain ⟨i', k', hk', rfl⟩ := D.exists_blk ℓ'
  have hi' : i' < D.N := by
    by_contra h; push Not at h; have := Nat.mul_le_mul_right D.B h; omega
  have hii' : i ≤ i' := by
    by_contra h; push Not at h; have := Nat.mul_le_mul_right D.B h; rw [Nat.succ_mul] at this
    omega
  have hsame : i = i' → k < k' := fun h => by subst h; omega
  have hi : i < D.N := lt_of_le_of_lt hii' hi'
  have hne : i ≠ i' → D.W i ≠ D.W i' := fun h hW => h (hWinj i i' hi hi' hW)
  have kind : ∀ k, k < D.B → k + 1 ≤ D.R ∨ k = D.R ∨ k = D.R + 1 ∨ k = D.R + 2 := by
    intro k hk; omega
  rcases kind k hk with hA | rfl | rfl | rfl <;> rcases kind k' hk' with hA' | rfl | rfl | rfl
  -- (A, A)
  · rw [D.img_A hE hA] at hy; rw [D.img_A hE hA'] at hy'
    rcases eq_or_lt_of_le hii' with rfl | hlt'
    · have hkk := hsame rfl
      rcases hF.P1 i (k + 1) (k' + 1) (by omega) hA' ⟨hy, hy'⟩ with h | h
      · rw [mem_singleton_iff] at h
        have hb1 : D.toData.b (i * D.B + k + 1) = D.θ i := (D.at_A (k := k + 1) (by omega)).1
        have hf1 : D.toData.f (i * D.B + k + 1) = D.W i := (D.at_A (k := k + 1) (by omega)).2.2.1
        rw [h, ← hf1]
        exact ZigZag.Data.mem_CF_bot (hb1.trans (D.at_A hA').1.symm)
      · obtain ⟨hk1, hseg⟩ := mem_ite_empty.1 h
        have hk1' : k' = k + 1 := by omega
        subst hk1'
        have hf1 : D.toData.f (i * D.B + k + 1) = D.W i := (D.at_A (k := k + 1) (by omega)).2.2.1
        have hg1 : D.toData.g (i * D.B + k + 1) = D.H i (k + 1 + 1) :=
          (D.at_A (k := k + 1) (by omega)).2.2.2
        exact ZigZag.Data.mem_CF_adj (by rw [hf1, hg1]; exact hseg)
    · have h := hF.P2 i i' (k + 1) (k' + 1) hA hA' (hne hlt'.ne) ⟨hy, hy'⟩
      simp at h
  -- (A, B)
  · rw [D.img_A hE hA] at hy; rw [D.img_B] at hy'
    have h := hF.P3 i' i (k + 1) hA ⟨hy, hy'⟩
    by_cases hii : i = i'
    · subst hii
      simp only [↓reduceIte] at h
      by_cases h1 : k + 1 = D.R
      · simp only [h1, ↓reduceIte] at h
        have hf1 : D.toData.f (i * D.B + k + 1) = D.m i := by
          rw [show i * D.B + k + 1 = i * D.B + D.R by omega]; exact (D.at_B (i := i)).2.2.1
        have hg1 : D.toData.g (i * D.B + k + 1) = D.H i D.R := by
          rw [show i * D.B + k + 1 = i * D.B + D.R by omega]; exact (D.at_B (i := i)).2.2.2
        have : i * D.B + D.R = i * D.B + k + 1 := by omega
        rw [this]
        exact ZigZag.Data.mem_CF_adj (by rw [hf1, hg1]; exact h)
      by_cases h2 : k + 1 + 1 = D.R
      · simp only [h1, h2, ↓reduceIte, mem_singleton_iff] at h
        have hc1 : D.toData.c (i * D.B + k + 1) = D.x i D.R := by
          rw [← h2]; exact (D.at_A (i := i) (k := k + 1) (by omega)).2.1
        have hg1 : D.toData.g (i * D.B + k + 1) = D.H i D.R := by
          rw [← h2]; exact (D.at_A (i := i) (k := k + 1) (by omega)).2.2.2
        rw [h, ← hg1]
        exact ZigZag.Data.mem_CF_top (hc1.trans (D.at_B (i := i)).2.1.symm)
      · simp only [h1, h2, ↓reduceIte] at h
        exact absurd h (Set.notMem_empty _)
    · simp only [hne hii, ↓reduceIte, show k + 1 ≠ 0 by omega, and_false] at h
      exact absurd h (Set.notMem_empty _)
  -- (A, C)
  · rw [D.img_A hE hA] at hy; rw [D.img_C] at hy'
    have h := hF.P4 i' i (k + 1) hA ⟨hy, hy'⟩
    by_cases h1 : D.W i = D.W (i' + 1)
    · obtain ⟨hNi', -⟩ : i' + 1 = D.N ∧ i = 0 := by
        rcases hWsucc i i' hi hi' h1 with h5 | h5
        · omega
        · exact h5
      by_cases h3 : k + 1 = 1
      · simp only [h1, h3, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, mem_singleton_iff] at h
        have hc : D.toData.c (i' * D.B + (D.R + 1) + 1) = D.θ D.N := by
          rw [← hNi']; exact (D.at_D (i := i')).2.1
        rw [h, hNi', ← gL]
        exact ZigZag.Data.mem_CF_seamTop (hc.trans cL.symm)
      · simp only [h1, h3, ↓reduceIte, show k + 1 ≠ 0 by omega] at h
        exact absurd h (Set.notMem_empty _)
    · by_cases h4 : D.W i = D.W i' ∧ k + 1 = D.R
      · obtain ⟨hW, hk1⟩ := h4
        have hii : i = i' := hWinj i i' hi hi' hW
        subst hii
        rw [ite_eq_right h1, ite_eq_left ⟨rfl, hk1⟩, mem_singleton_iff] at h
        have hb1 : D.toData.b (i * D.B + k + 1) = D.μ i := by
          rw [show i * D.B + k + 1 = i * D.B + D.R by omega]; exact (D.at_B (i := i)).1
        have hf1 : D.toData.f (i * D.B + k + 1) = D.m i := by
          rw [show i * D.B + k + 1 = i * D.B + D.R by omega]; exact (D.at_B (i := i)).2.2.1
        rw [h, ← hf1]
        exact ZigZag.Data.mem_CF_bot (hb1.trans (D.at_C (i := i)).1.symm)
      · simp only [h1, h4, ↓reduceIte] at h
        exact absurd h (Set.notMem_empty _)
  -- (A, D)
  · rw [D.img_A hE hA] at hy; rw [D.img_D hP hE] at hy'
    by_cases hW : D.W i = D.W (i' + 1)
    · obtain ⟨hNi', hi0⟩ : i' + 1 = D.N ∧ i = 0 := by
        rcases hWsucc i i' hi hi' hW with h5 | h5
        · omega
        · exact h5
      subst hi0
      have hsec : D.Sec (i' + 1) 0 = D.Sec 0 0 := by
        unfold Sec; rw [hNi', hWN, hHN, hHN]
      rw [hsec] at hy'
      have h := hF.P1 0 0 (k + 1) (by omega) hA ⟨hy', hy⟩
      have hseam : i' * D.B + (D.R + 2) + 1 = D.N * D.B := by rw [← hNi']; unfold B; ring
      refine ZigZag.Data.mem_CF_seam hseam ?_
      rw [fL, gL, hWN, hHN]
      rcases h with h | h
      · rw [mem_singleton_iff] at h; rw [h]; exact left_mem_segment ℝ _ _
      · exact (mem_ite_empty.1 h).2
    · have h := hF.P2 i (i' + 1) (k + 1) 0 hA (by omega) hW ⟨hy, hy'⟩
      simp only [show (0 : ℕ) ≠ D.R by omega, false_and, and_false, ↓reduceIte, union_empty] at h
      obtain ⟨⟨hW', hk1, -⟩, h⟩ := mem_ite_empty.1 h
      rw [mem_singleton_iff] at h
      have hii : i' = i := hWsucc2 i' i hi' hi hW'
      subst hii
      have hb1 : D.toData.b (i' * D.B + k + 1) = D.μ i' := by
        have := (D.at_B (i := i')).1; rwa [← hk1] at this
      have hf1 : D.toData.f (i' * D.B + k + 1) = D.m i' := by
        have := (D.at_B (i := i')).2.2.1; rwa [← hk1] at this
      rw [h, ← hf1]
      exact ZigZag.Data.mem_CF_bot (hb1.trans (D.at_D (i := i')).1.symm)
  -- (B, A)
  · rw [D.img_B] at hy; rw [D.img_A hE hA'] at hy'
    have hlt' : i < i' := by
      rcases eq_or_lt_of_le hii' with rfl | h
      · have := hsame rfl; omega
      · exact h
    have h := hF.P3 i i' (k' + 1) hA' ⟨hy', hy⟩
    simp only [show ¬ D.W i' = D.W i from fun h => hne hlt'.ne h.symm, ↓reduceIte,
      show k' + 1 ≠ 0 by omega, and_false] at h
    exact absurd h (Set.notMem_empty _)
  -- (B, B)
  · rw [D.img_B] at hy; rw [D.img_B] at hy'
    have hlt' : i < i' := by
      rcases eq_or_lt_of_le hii' with rfl | h
      · have := hsame rfl; omega
      · exact h
    have hmem : y ∈ (D.Br0 i ∪ D.Br1 i) ∩ (D.Br0 i' ∪ D.Br1 i') := ⟨Or.inl hy, Or.inl hy'⟩
    rw [hF.P6 i i' (hne hlt'.ne)] at hmem
    exact absurd hmem (Set.notMem_empty _)
  -- (B, C)
  · rw [D.img_B] at hy; rw [D.img_C] at hy'
    rcases eq_or_lt_of_le hii' with rfl | hlt'
    · have h := hF.P5 i ⟨hy, hy'⟩
      have hf1 : D.toData.f (i * D.B + D.R + 1) = D.m i := (D.at_C (i := i)).2.2.1
      have hg1 : D.toData.g (i * D.B + D.R + 1) = D.p i := (D.at_C (i := i)).2.2.2
      exact ZigZag.Data.mem_CF_adj (by rw [hf1, hg1]; exact h)
    · have hmem : y ∈ (D.Br0 i ∪ D.Br1 i) ∩ (D.Br0 i' ∪ D.Br1 i') := ⟨Or.inl hy, Or.inr hy'⟩
      rw [hF.P6 i i' (hne hlt'.ne)] at hmem
      exact absurd hmem (Set.notMem_empty _)
  -- (B, D)
  · rw [D.img_B] at hy; rw [D.img_D hP hE] at hy'
    have h := hF.P3 i (i' + 1) 0 (by omega) ⟨hy', hy⟩
    by_cases h1 : D.W (i' + 1) = D.W i
    · simp only [h1, ↓reduceIte, show (0 : ℕ) ≠ D.R by omega, show 0 + 1 ≠ D.R by omega] at h
      exact absurd h (Set.notMem_empty _)
    · by_cases h4 : D.W (i' + 1) = D.W (i + 1)
      · rw [ite_eq_right h1, ite_eq_left ⟨h4, rfl⟩, mem_singleton_iff] at h
        have hii : i' = i := hWsucc2 i' i hi' hi h4
        subst hii
        have hb1 : D.toData.b (i' * D.B + D.R + 1) = D.μ i' := (D.at_C (i := i')).1
        have hf1 : D.toData.f (i' * D.B + D.R + 1) = D.m i' := (D.at_C (i := i')).2.2.1
        rw [h, ← hf1]
        exact ZigZag.Data.mem_CF_bot (hb1.trans (D.at_D (i := i')).1.symm)
      · simp only [h1, h4, false_and, ↓reduceIte] at h
        exact absurd h (Set.notMem_empty _)
  -- (C, A)
  · rw [D.img_C] at hy; rw [D.img_A hE hA'] at hy'
    have hlt' : i < i' := by
      rcases eq_or_lt_of_le hii' with rfl | h
      · have := hsame rfl; omega
      · exact h
    have h := hF.P4 i i' (k' + 1) hA' ⟨hy', hy⟩
    by_cases h1 : D.W i' = D.W (i + 1)
    · have hi1 : i' = i + 1 := hWinj i' (i + 1) hi' (by omega) h1
      subst hi1
      by_cases h3 : k' + 1 = 1
      · simp only [h3, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, mem_singleton_iff] at h
        have hk0 : k' = 0 := by omega
        subst hk0
        have hc1 : D.toData.c (i * D.B + (D.R + 1) + 1) = D.θ (i + 1) := (D.at_D (i := i)).2.1
        have hg1 : D.toData.g (i * D.B + (D.R + 1) + 1) = D.H (i + 1) 1 :=
          (D.at_D (i := i)).2.2.2
        rw [h, ← hg1]
        refine ZigZag.Data.mem_CF_top (hc1.trans ?_)
        have := (D.at_A (i := i + 1) (k := 0) (by omega)).2.1
        rw [zero_add, x_one] at this
        exact this.symm
      · simp only [h3, ↓reduceIte, show k' + 1 ≠ 0 by omega] at h
        exact absurd h (Set.notMem_empty _)
    · have h4 : ¬ D.W i' = D.W i := fun h => hlt'.ne' (hWinj i' i hi' hi h)
      simp only [h1, h4, false_and, ↓reduceIte] at h
      exact absurd h (Set.notMem_empty _)
  -- (C, B)
  · rw [D.img_C] at hy; rw [D.img_B] at hy'
    have hlt' : i < i' := by
      rcases eq_or_lt_of_le hii' with rfl | h
      · have := hsame rfl; omega
      · exact h
    have hmem : y ∈ (D.Br0 i ∪ D.Br1 i) ∩ (D.Br0 i' ∪ D.Br1 i') := ⟨Or.inr hy, Or.inl hy'⟩
    rw [hF.P6 i i' (hne hlt'.ne)] at hmem
    exact absurd hmem (Set.notMem_empty _)
  -- (C, C)
  · rw [D.img_C] at hy; rw [D.img_C] at hy'
    have hlt' : i < i' := by
      rcases eq_or_lt_of_le hii' with rfl | h
      · have := hsame rfl; omega
      · exact h
    have hmem : y ∈ (D.Br0 i ∪ D.Br1 i) ∩ (D.Br0 i' ∪ D.Br1 i') := ⟨Or.inr hy, Or.inr hy'⟩
    rw [hF.P6 i i' (hne hlt'.ne)] at hmem
    exact absurd hmem (Set.notMem_empty _)
  -- (C, D)
  · rw [D.img_C] at hy; rw [D.img_D hP hE] at hy'
    have h := hF.P4 i (i' + 1) 0 (by omega) ⟨hy', hy⟩
    rcases eq_or_lt_of_le hii' with rfl | hlt'
    · simp only [↓reduceIte] at h
      have hf1 : D.toData.f (i * D.B + (D.R + 1) + 1) = D.m i := (D.at_D (i := i)).2.2.1
      have hg1 : D.toData.g (i * D.B + (D.R + 1) + 1) = D.H (i + 1) 1 := (D.at_D (i := i)).2.2.2
      have : i * D.B + (D.R + 2) = i * D.B + (D.R + 1) + 1 := by ring
      rw [this]
      exact ZigZag.Data.mem_CF_adj (by rw [hf1, hg1]; exact h)
    · have h1 : ¬ D.W (i' + 1) = D.W (i + 1) := fun h => hlt'.ne' (hWsucc2 i' i hi' hi h)
      simp only [h1, ↓reduceIte, show (0 : ℕ) ≠ D.R by omega, and_false] at h
      exact absurd h (Set.notMem_empty _)
  -- (D, A)
  · rw [D.img_D hP hE] at hy; rw [D.img_A hE hA'] at hy'
    have hlt' : i < i' := by
      rcases eq_or_lt_of_le hii' with rfl | h
      · have := hsame rfl; omega
      · exact h
    by_cases hW : D.W (i + 1) = D.W i'
    · have hi1 : i + 1 = i' := hWinj (i + 1) i' (by omega) hi' hW
      subst hi1
      rcases hF.P1 (i + 1) 0 (k' + 1) (by omega) hA' ⟨hy, hy'⟩ with h | h
      · rw [mem_singleton_iff] at h
        have hb1 : D.toData.b (i * D.B + (D.R + 2) + 1) = D.θ (i + 1) := by
          rw [succ_D]; exact (D.at_A (k := 0) (by omega)).1
        have hf1 : D.toData.f (i * D.B + (D.R + 2) + 1) = D.W (i + 1) := by
          rw [succ_D]; exact (D.at_A (k := 0) (by omega)).2.2.1
        rw [h, ← hf1]
        exact ZigZag.Data.mem_CF_bot (hb1.trans (D.at_A hA').1.symm)
      · obtain ⟨hk1, h⟩ := mem_ite_empty.1 h
        have hk0 : k' = 0 := by omega
        subst hk0
        have hf1 : D.toData.f (i * D.B + (D.R + 2) + 1) = D.W (i + 1) := by
          rw [succ_D]; exact (D.at_A (k := 0) (by omega)).2.2.1
        have hg1 : D.toData.g (i * D.B + (D.R + 2) + 1) = D.H (i + 1) (0 + 1) := by
          rw [succ_D]; exact (D.at_A (k := 0) (by omega)).2.2.2
        rw [show (i + 1) * D.B + 0 = i * D.B + (D.R + 2) + 1 from (succ_D).symm]
        exact ZigZag.Data.mem_CF_adj (by rw [hf1, hg1]; exact h)
    · have h := hF.P2 (i + 1) i' 0 (k' + 1) (by omega) hA' hW ⟨hy, hy'⟩
      simp only [show (0 : ℕ) ≠ D.R by omega, false_and, and_false, ↓reduceIte, empty_union] at h
      obtain ⟨⟨hW', -, -⟩, -⟩ := mem_ite_empty.1 h
      exact absurd (hWsucc2 i i' hi hi' hW') hlt'.ne
  -- (D, B)
  · rw [D.img_D hP hE] at hy; rw [D.img_B] at hy'
    have hlt' : i < i' := by
      rcases eq_or_lt_of_le hii' with rfl | h
      · have := hsame rfl; omega
      · exact h
    have h := hF.P3 i' (i + 1) 0 (by omega) ⟨hy, hy'⟩
    by_cases h1 : D.W (i + 1) = D.W i'
    · simp only [h1, ↓reduceIte, show (0 : ℕ) ≠ D.R by omega, show 0 + 1 ≠ D.R by omega] at h
      exact absurd h (Set.notMem_empty _)
    · have h4 : ¬ D.W (i + 1) = D.W (i' + 1) := fun h => hlt'.ne (hWsucc2 i i' hi hi' h)
      simp only [h1, h4, false_and, ↓reduceIte] at h
      exact absurd h (Set.notMem_empty _)
  -- (D, C)
  · rw [D.img_D hP hE] at hy; rw [D.img_C] at hy'
    have hlt' : i < i' := by
      rcases eq_or_lt_of_le hii' with rfl | h
      · have := hsame rfl; omega
      · exact h
    have h := hF.P4 i' (i + 1) 0 (by omega) ⟨hy, hy'⟩
    have h1 : ¬ D.W (i + 1) = D.W (i' + 1) := fun h => hlt'.ne (hWsucc2 i i' hi hi' h)
    simp only [h1, ↓reduceIte, show (0 : ℕ) ≠ D.R by omega, and_false] at h
    exact absurd h (Set.notMem_empty _)
  -- (D, D)
  · rw [D.img_D hP hE] at hy; rw [D.img_D hP hE] at hy'
    have hlt' : i < i' := by
      rcases eq_or_lt_of_le hii' with rfl | h
      · have := hsame rfl; omega
      · exact h
    have hW : D.W (i + 1) ≠ D.W (i' + 1) := fun h => hlt'.ne (hWsucc2 i i' hi hi' h)
    have h := hF.P2 (i + 1) (i' + 1) 0 0 (by omega) (by omega) hW ⟨hy, hy'⟩
    simp only [show (0 : ℕ) ≠ D.R by omega, false_and, and_false, ↓reduceIte, union_empty] at h
    exact absurd h (Set.notMem_empty _)


/-! ### Nondegeneracy -/

omit [NormedAddCommGroup E] in
/-- Three points are affinely independent (in symmetric form). -/
def Ind3 {E : Type*} [AddCommGroup E] [Module ℝ E] (a b c : E) : Prop :=
  ∀ x y z : ℝ, x + y + z = 0 → x • a + y • b + z • c = 0 → x = 0 ∧ y = 0 ∧ z = 0

theorem Ind3.rot {a b c : E} (h : Ind3 a b c) : Ind3 b c a := fun x y z hs he => by
  obtain ⟨h1, h2, h3⟩ := h z x y (by linarith) (by rw [← he]; abel)
  exact ⟨h2, h3, h1⟩

/-- An affine function equal on two distinct points and different on a third. -/
theorem ind3_of_affine (φ : E →ᴬ[ℝ] ℝ) {a b c : E} (hbc : φ b = φ c) (ha : φ a ≠ φ b)
    (hne : b ≠ c) : Ind3 a b c := by
  intro x y z hs he
  have hφ : ∀ v, φ v = φ.contLinear v + φ 0 := fun v => by
    have := φ.decomp; rw [this]; simp
  have h1 := congrArg φ.contLinear he
  simp only [map_add, map_smul, map_zero, smul_eq_mul] at h1
  have h2 : x * (φ a - φ b) = 0 := by
    rw [hφ b, hφ c] at hbc
    rw [hφ a, hφ b]
    have : z = -x - y := by linarith
    subst this
    have hbc' : φ.contLinear b = φ.contLinear c := by linarith
    rw [hbc'] at h1 ⊢
    linear_combination h1
  have hx : x = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact h
    · exact absurd (sub_eq_zero.1 h) ha
  subst hx
  have hz : z = -y := by linarith
  subst hz
  have : y • (b - c) = 0 := by rw [← he]; module
  rcases smul_eq_zero.1 this with h | h
  · exact ⟨rfl, h, by simp [h]⟩
  · exact absurd (sub_eq_zero.1 h) hne

theorem nondeg_top {Z : ZigZag.Data E} {ℓ : ℕ} (hf : Z.f (ℓ + 1) = Z.f ℓ)
    (h : Ind3 (Z.f ℓ) (Z.g ℓ) (Z.g (ℓ + 1))) : Z.Nondeg ℓ := fun α β he => by
  unfold ZigZag.Data.V at he
  rw [hf, sub_self, zero_add] at he
  obtain ⟨h1, h2, h3⟩ := h (-α) (α - β) β (by ring) (by rw [← he]; module)
  exact ⟨by linarith, h3⟩

theorem nondeg_bot {Z : ZigZag.Data E} {ℓ : ℕ} (hg : Z.g (ℓ + 1) = Z.g ℓ)
    (h : Ind3 (Z.f ℓ) (Z.g ℓ) (Z.f (ℓ + 1))) : Z.Nondeg ℓ := fun α β he => by
  unfold ZigZag.Data.V at he
  rw [hg, sub_self, add_zero] at he
  obtain ⟨h1, h2, h3⟩ := h (-α - β) α β (by ring) (by rw [← he]; module)
  exact ⟨h2, h3⟩

/-- **All image triangles are nondegenerate.** -/
theorem nondeg (hP : D.Params) (hE : D.Ends)
    (hS : ∀ i r, r ≤ D.R → Ind3 (D.W i) (D.H i r) (D.H i (r + 1)))
    (hB0 : ∀ i, Ind3 (D.m i) (D.H i D.R) (D.p i))
    (hB1 : ∀ i, Ind3 (D.m i) (D.p i) (D.H (i + 1) 1)) {ℓ : ℕ} : D.toData.Nondeg ℓ := by
  have hR := hP.hR
  obtain ⟨i, k, hk, rfl⟩ := D.exists_blk ℓ
  have hB : D.B = D.R + 3 := rfl
  have kind : k + 2 ≤ D.R ∨ k + 1 = D.R ∨ k = D.R ∨ k = D.R + 1 ∨ k = D.R + 2 := by omega
  rcases kind with h | h | rfl | rfl | rfl
  · obtain ⟨-, -, f1, g1⟩ := D.at_A (i := i) (k := k) (by omega)
    obtain ⟨-, -, f2, g2⟩ := D.at_A (i := i) (k := k + 1) (by omega)
    refine nondeg_top (by rw [show i * D.B + k + 1 = i * D.B + (k + 1) by ring, f1, f2]) ?_
    rw [show i * D.B + k + 1 = i * D.B + (k + 1) by ring, f1, g1, g2]
    exact hS i (k + 1) (by omega)
  · obtain ⟨-, -, f1, g1⟩ := D.at_A (i := i) (k := k) (by omega)
    obtain ⟨-, -, f2, g2⟩ := D.at_B (i := i)
    have e : i * D.B + k + 1 = i * D.B + D.R := by omega
    refine nondeg_bot (by rw [e, g1, g2, h]) ?_
    rw [e, f1, g1, f2, h, ← hE.last i]
    exact hS i D.R le_rfl
  · obtain ⟨-, -, f1, g1⟩ := D.at_B (i := i)
    obtain ⟨-, -, f2, g2⟩ := D.at_C (i := i)
    have e : i * D.B + D.R + 1 = i * D.B + (D.R + 1) := by ring
    refine nondeg_top (by rw [e, f1, f2]) ?_
    rw [e, f1, g1, g2]
    exact hB0 i
  · obtain ⟨-, -, f1, g1⟩ := D.at_C (i := i)
    obtain ⟨-, -, f2, g2⟩ := D.at_D (i := i)
    have e : i * D.B + (D.R + 1) + 1 = i * D.B + (D.R + 2) := by ring
    refine nondeg_top (by rw [e, f1, f2]) ?_
    rw [e, f1, g1, g2]
    exact hB1 i
  · obtain ⟨-, -, f1, g1⟩ := D.at_D (i := i)
    obtain ⟨-, -, f2, g2⟩ := D.at_A (i := i + 1) (k := 0) (by omega)
    refine nondeg_bot (by rw [succ_D, g1, g2]) ?_
    rw [succ_D, f1, g1, f2, ← hE.first i]
    exact (hS (i + 1) 0 (by omega)).rot

end Blocks

end PushOne

end TopComb.MW
