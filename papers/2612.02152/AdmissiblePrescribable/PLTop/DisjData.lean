module

public import AdmissiblePrescribable.PLTop.Disjunction
public import AdmissiblePrescribable.PLTop.IntOrient
public import AdmissiblePrescribable.PLTop.Margin

@[expose] public section

/-!
# The setting of the proof of Thm 6.1

`DisjData r d` bundles the hypotheses of `GlobalDisjunctionStmt r d`: dimensions `dd`, a complex
`K`, a map `f` in general position and strong general position, an exact cell `σ` (faces
`σ₀, …, σ_{r-1}`, indexed from `0`) and two coincidences `x`, `y` of opposite signs. The proof
(assembled in `PLTop/DisjProof.lean`; the route is described in `docs/routes.tex`) anchors every
step at the two intersection points `X` and `Y`. This file derives what every step uses:

* the two intersection points `X = f(xⱼ) ≠ Y = f(yⱼ)`;
* the sheets of `f` at `xⱼ` and `yⱼ`: affine maps `AX j`, `AY j` that agree with `f` near `xⱼ`,
  `yⱼ` on `σⱼ`, and their linear parts in edge coordinates as blocks `JX j`, `JY j`;
* the block signs: `sheetSign (JX₀, …, JX_{r-1}) = c` and `sheetSign (JY₀, …) = -c`, `c = ±1`;
* the dimensions `qq i = ∑_{j ≤ i} dⱼ - i d` of the intersections of the first `i + 1` sheets;
* cleanliness of a point (`IsClean`) and the signs `sigX`, `sigY` of invariant 7.
-/

noncomputable section

open Set Filter Topology Module Finset

namespace AdmissiblePrescribable

/-- The hypotheses of `GlobalDisjunctionStmt r d` ([paper, Thm 6.1]), with the faces of the cell
indexed from `0`. -/
structure DisjData (r d : ℕ) where
  /-- The dimensions `d₀ ≤ ⋯ ≤ d_{r-1}`. -/
  dd : Fin r → ℕ
  two_le : 2 ≤ r
  five_le : 5 ≤ d
  mono : Monotone dd
  le_sub_two : ∀ i, dd i + 2 ≤ d
  three_le : ∃ i, 3 ≤ dd i
  sum_eq : ∑ i, dd i = (r - 1) * d
  /-- The ambient simplex `Δ_N`. -/
  N : ℕ
  /-- The complex. -/
  K : Cx N
  faces_le : ∀ ρ ∈ K.faces, ∃ i, #ρ ≤ dd i + 1
  /-- The map. -/
  f : (Fin (N + 1) → ℝ) → Fin d → ℝ
  gp : IsGP K dd f
  sgp : IsStrongGP K f
  /-- The cell. -/
  σ : Fin r → Finset (Fin (N + 1))
  exact : IsExactCell K dd σ
  /-- The coincidence of sign `+1`. -/
  x : Fin r → Fin (N + 1) → ℝ
  /-- The coincidence of sign `-1`. -/
  y : Fin r → Fin (N + 1) → ℝ
  hx : x ∈ interPts f σ
  hy : y ∈ interPts f σ
  sign_x : localSign f σ x = 1
  sign_y : localSign f σ y = -1

namespace DisjData

variable {r d : ℕ} (D : DisjData r d)

/-! ### Indices, faces, the points `X` and `Y` -/

/-- The first factor. -/
def i0 : Fin r := ⟨0, by have := D.two_le; omega⟩

/-- The last factor (of largest dimension). -/
def last : Fin r := ⟨r - 1, by have := D.two_le; omega⟩

/-- The first intersection point `X = f(xⱼ)`. -/
def X : Fin d → ℝ := D.f (D.x D.i0)

/-- The second intersection point `Y = f(yⱼ)`. -/
def Y : Fin d → ℝ := D.f (D.y D.i0)

theorem f_x (j : Fin r) : D.f (D.x j) = D.X := D.hx.2 j D.i0

theorem f_y (j : Fin r) : D.f (D.y j) = D.Y := D.hy.2 j D.i0

theorem card_faces (ρ : Finset (Fin (D.N + 1))) (hρ : ρ ∈ D.K.faces) : #ρ + 1 ≤ d := by
  obtain ⟨i, hi⟩ := D.faces_le ρ hρ
  have := D.le_sub_two i
  omega

theorem card_le_last (ρ : Finset (Fin (D.N + 1))) (hρ : ρ ∈ D.K.faces) :
    #ρ ≤ #(D.σ D.last) := by
  obtain ⟨i, hi⟩ := D.faces_le ρ hρ
  have h1 : D.dd i ≤ D.dd D.last := D.mono (Fin.le_def.2 (by simp only [last]; omega))
  rw [D.exact.2.2 D.last]
  omega

theorem card_σ (j : Fin r) : #(D.σ j) = D.dd j + 1 := D.exact.2.2 j

theorem isCell : IsCell D.K D.dd ((r - 1) * d) D.σ := D.exact.isCell D.sum_eq

theorem x_mem_openFace (j : Fin r) : D.x j ∈ openFace (D.σ j) :=
  (((D.gp.2.2.2 D.σ D.isCell).2 D.x D.hx).1 j).1

theorem y_mem_openFace (j : Fin r) : D.y j ∈ openFace (D.σ j) :=
  (((D.gp.2.2.2 D.σ D.isCell).2 D.y D.hy).1 j).1

theorem x_ne_y : D.x ≠ D.y := by
  intro h
  have h1 := D.sign_x
  rw [h, D.sign_y] at h1
  norm_num at h1

/-- A point of `|K|` with the image of a top coincidence `w` of a map `g` in strong general
position is one of the `wⱼ`. -/
private theorem eq_of_mem_interPts {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ}
    (hg : IsStrongGP D.K g) {w : Fin r → Fin (D.N + 1) → ℝ} (hw : w ∈ interPts g D.σ)
    {p : Fin (D.N + 1) → ℝ} (hp : p ∈ D.K.space) (hgp : ∀ j, g p = g (w j)) :
    ∃ j, p = w j :=
  hg.eq_of_mem_interPts D.card_faces (by have := D.two_le; omega) D.exact.1 D.exact.2.1
    D.isCell.2 hw hp hgp

/-- `X ≠ Y`: otherwise `x`, `y` would give an `(r+1)`-fold point. -/
theorem X_ne_Y : D.X ≠ D.Y := by
  intro hXY
  obtain ⟨j, hj⟩ : ∃ j, D.x j ≠ D.y j := by
    by_contra h
    push Not at h
    exact D.x_ne_y (funext h)
  obtain ⟨i, hi⟩ := D.eq_of_mem_interPts D.sgp D.hx
    (face_subset_space (D.exact.1 j) (D.hy.1 j)) (fun i => by rw [D.f_y, D.f_x, hXY])
  have hsj := (D.y_mem_openFace j).2
  have hsi := (D.x_mem_openFace i).2
  rw [hi, hsi] at hsj
  by_cases hij : i = j
  · subst hij
    exact hj hi.symm
  · have hdisj := D.exact.2.1 i j hij
    rw [hsj, Finset.disjoint_self_iff_empty] at hdisj
    exact (D.K.nonempty_of_mem _ (D.exact.1 j)).ne_empty hdisj

/-- The preimages of `X` in `|K|` under a map in strong general position with the coincidence
`x` are the `xⱼ`. -/
theorem eq_x_of_eq_X {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ} (hg : IsStrongGP D.K g)
    (hx : D.x ∈ interPts g D.σ) {p : Fin (D.N + 1) → ℝ} (hp : p ∈ D.K.space)
    (hgp : ∀ j, g p = g (D.x j)) : ∃ j, p = D.x j :=
  D.eq_of_mem_interPts hg hx hp hgp

theorem eq_y_of_eq_Y {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ} (hg : IsStrongGP D.K g)
    (hy : D.y ∈ interPts g D.σ) {p : Fin (D.N + 1) → ℝ} (hp : p ∈ D.K.space)
    (hgp : ∀ j, g p = g (D.y j)) : ∃ j, p = D.y j :=
  D.eq_of_mem_interPts hg hy hp hgp

/-! ### The sheets at `X` and `Y` -/

theorem exists_sheet_x (j : Fin r) : ∃ A : (Fin (D.N + 1) → ℝ) →ᵃ[ℝ] Fin d → ℝ,
    ∃ ε > 0, ∀ z ∈ face (D.σ j), dist z (D.x j) < ε → D.f z = A z := by
  obtain ⟨ε, hε, A, hA⟩ := (((D.gp.2.2.2 D.σ D.isCell).2 D.x D.hx).1 j).2
  exact ⟨A, ε, hε, hA⟩

theorem exists_sheet_y (j : Fin r) : ∃ A : (Fin (D.N + 1) → ℝ) →ᵃ[ℝ] Fin d → ℝ,
    ∃ ε > 0, ∀ z ∈ face (D.σ j), dist z (D.y j) < ε → D.f z = A z := by
  obtain ⟨ε, hε, A, hA⟩ := (((D.gp.2.2.2 D.σ D.isCell).2 D.y D.hy).1 j).2
  exact ⟨A, ε, hε, hA⟩

/-- The sheet of `f` at `xⱼ`: an affine map equal to `f` near `xⱼ` on `σⱼ`. -/
def AX (j : Fin r) : (Fin (D.N + 1) → ℝ) →ᵃ[ℝ] Fin d → ℝ := (D.exists_sheet_x j).choose

/-- The sheet of `f` at `yⱼ`. -/
def AY (j : Fin r) : (Fin (D.N + 1) → ℝ) →ᵃ[ℝ] Fin d → ℝ := (D.exists_sheet_y j).choose

theorem AX_spec (j : Fin r) :
    ∃ ε > 0, ∀ z ∈ face (D.σ j), dist z (D.x j) < ε → D.f z = D.AX j z :=
  (D.exists_sheet_x j).choose_spec

theorem AY_spec (j : Fin r) :
    ∃ ε > 0, ∀ z ∈ face (D.σ j), dist z (D.y j) < ε → D.f z = D.AY j z :=
  (D.exists_sheet_y j).choose_spec

theorem AX_x (j : Fin r) : D.AX j (D.x j) = D.X := by
  obtain ⟨ε, hε, h⟩ := D.AX_spec j
  rw [← h _ (D.hx.1 j) (by rwa [dist_self]), D.f_x]

theorem AY_y (j : Fin r) : D.AY j (D.y j) = D.Y := by
  obtain ⟨ε, hε, h⟩ := D.AY_spec j
  rw [← h _ (D.hy.1 j) (by rwa [dist_self]), D.f_y]

/-- The sheet at `xⱼ` in edge coordinates of `σⱼ`, as a block. -/
def JX (j : Fin r) : Block d := ⟨#(D.σ j) - 1, (D.AX j).linear ∘ₗ edgeMap (D.σ j)⟩

/-- The sheet at `yⱼ` in edge coordinates of `σⱼ`, as a block. -/
def JY (j : Fin r) : Block d := ⟨#(D.σ j) - 1, (D.AY j).linear ∘ₗ edgeMap (D.σ j)⟩

/-- The block signs at `x` and `y` are opposite units. -/
theorem exists_sheetSign : ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ sheetSign (List.ofFn D.JX) = c ∧
    sheetSign (List.ofFn D.JY) = -c := by
  obtain ⟨c, hc, H⟩ := exists_localSign_eq (d := d) D.σ
  have h1 := H D.f D.x D.AX D.x_mem_openFace D.AX_spec
  have h2 := H D.f D.y D.AY D.y_mem_openFace D.AY_spec
  rw [D.sign_x] at h1
  rw [D.sign_y] at h2
  change 1 = c * sheetSign (List.ofFn D.JX) at h1
  change -1 = c * sheetSign (List.ofFn D.JY) at h2
  refine ⟨c, hc, ?_, ?_⟩ <;> rcases hc with rfl | rfl <;> omega

/-- The sheets at `X` meet only in `X`: `⋂ⱼ range JXⱼ = 0`. -/
private theorem sheetSign_JX_ne_zero : sheetSign (List.ofFn D.JX) ≠ 0 := by
  obtain ⟨c, hc, h, -⟩ := D.exists_sheetSign
  rw [h]
  rcases hc with rfl | rfl <;> norm_num

private theorem sheetSign_JY_ne_zero : sheetSign (List.ofFn D.JY) ≠ 0 := by
  obtain ⟨c, hc, -, h⟩ := D.exists_sheetSign
  rw [h]
  rcases hc with rfl | rfl <;> norm_num

theorem range_JX_inter {v : Fin d → ℝ} (hv : ∀ j, v ∈ LinearMap.range (D.JX j).2) : v = 0 := by
  refine sheetSign_ne_zero_inter D.sheetSign_JX_ne_zero fun b hb => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
  exact hv j

theorem range_JY_inter {v : Fin d → ℝ} (hv : ∀ j, v ∈ LinearMap.range (D.JY j).2) : v = 0 := by
  refine sheetSign_ne_zero_inter D.sheetSign_JY_ne_zero fun b hb => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
  exact hv j

/-! ### The dimensions `qᵢ` -/

/-- `qq i = ∑_{j ≤ i} dⱼ - i d`: the dimension of the intersection of the sheets `0, …, i`. -/
def qq (i : ℕ) : ℕ := (∑ j ∈ univ.filter (fun j : Fin r => (j : ℕ) ≤ i), D.dd j) - i * d

/-- `2 r ≤ d`, from `(r - 1) d = ∑ dᵢ ≤ r (d - 2)`. -/
theorem two_mul_le (D : DisjData r d) : 2 * r ≤ d := by
  have h2 : ∑ i, (D.dd i + 2) ≤ ∑ _i : Fin r, d :=
    Finset.sum_le_sum fun i _ => D.le_sub_two i
  rw [Finset.sum_add_distrib, D.sum_eq] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  have := D.two_le
  have h3 : r * d = (r - 1) * d + d := by
    conv_lhs => rw [show r = r - 1 + 1 by omega]
    ring
  omega

private theorem card_filter_val_le (i : ℕ) (hi : i < r) :
    #(univ.filter (fun j : Fin r => (j : ℕ) ≤ i)) = i + 1 := by
  have : univ.filter (fun j : Fin r => (j : ℕ) ≤ i) = Finset.Iic ⟨i, hi⟩ := by
    ext j
    simp [Fin.le_def]
  rw [this, Fin.card_Iic]

private theorem card_filter_not_val_le (i : ℕ) (hi : i < r) :
    #(univ.filter (fun j : Fin r => ¬ (j : ℕ) ≤ i)) = r - 1 - i := by
  have : univ.filter (fun j : Fin r => ¬ (j : ℕ) ≤ i) = Finset.Ioi ⟨i, hi⟩ := by
    ext j
    simp [Fin.lt_def]
  rw [this, Fin.card_Ioi]

private theorem psum_split (i : ℕ) :
    ∑ j ∈ univ.filter (fun j : Fin r => (j : ℕ) ≤ i), D.dd j +
      ∑ j ∈ univ.filter (fun j : Fin r => ¬ (j : ℕ) ≤ i), D.dd j = (r - 1) * d := by
  rw [Finset.sum_filter_add_sum_filter_not, D.sum_eq]

/-- `∑_{j ≤ i} dⱼ ≥ i d + 2 (r - 1 - i)`: the later terms are `≤ d - 2`. -/
private theorem psum_lower (i : ℕ) (hi : i < r) :
    i * d + 2 * (r - 1 - i) ≤ ∑ j ∈ univ.filter (fun j : Fin r => (j : ℕ) ≤ i), D.dd j := by
  have hsplit := D.psum_split i
  have hbound : ∑ j ∈ univ.filter (fun j : Fin r => ¬ (j : ℕ) ≤ i), D.dd j ≤
      #(univ.filter (fun j : Fin r => ¬ (j : ℕ) ≤ i)) • (d - 2) :=
    Finset.sum_le_card_nsmul _ _ _ (fun j _ => by have := D.le_sub_two j; omega)
  rw [card_filter_not_val_le i hi, smul_eq_mul] at hbound
  have e1 : (r - 1) * d = i * d + (r - 1 - i) * d := by
    rw [← add_mul]
    congr 1
    omega
  have e2 : (r - 1 - i) * (d - 2) + 2 * (r - 1 - i) = (r - 1 - i) * d := by
    rw [mul_comm 2, ← mul_add]
    congr 1
    have := D.five_le
    omega
  omega

/-- Chebyshev: for monotone `dd`, `r ∑_{j ≤ i} dⱼ ≤ (i + 1) (r - 1) d`. -/
private theorem psum_upper (i : ℕ) (hi : i < r) :
    r * ∑ j ∈ univ.filter (fun j : Fin r => (j : ℕ) ≤ i), D.dd j ≤ (i + 1) * ((r - 1) * d) := by
  have hsplit := D.psum_split i
  set P := ∑ j ∈ univ.filter (fun j : Fin r => (j : ℕ) ≤ i), D.dd j
  set Q := ∑ j ∈ univ.filter (fun j : Fin r => ¬ (j : ℕ) ≤ i), D.dd j
  have h1 := Finset.sum_le_card_nsmul (univ.filter (fun j : Fin r => (j : ℕ) ≤ i)) D.dd
    (D.dd ⟨i, hi⟩) (fun j hj => D.mono (Fin.le_def.2 (Finset.mem_filter.1 hj).2))
  have h2 := Finset.card_nsmul_le_sum (univ.filter (fun j : Fin r => ¬ (j : ℕ) ≤ i)) D.dd
    (D.dd ⟨i, hi⟩) (fun j hj => D.mono (Fin.le_def.2
      (show i ≤ (j : ℕ) by have := (Finset.mem_filter.1 hj).2; omega)))
  rw [card_filter_val_le i hi, smul_eq_mul] at h1
  rw [card_filter_not_val_le i hi, smul_eq_mul] at h2
  obtain ⟨k, hk⟩ : ∃ k, r = i + 1 + k := ⟨r - 1 - i, by omega⟩
  have hk' : r - 1 - i = k := by omega
  rw [hk'] at h2
  calc r * P = (i + 1) * P + k * P := by rw [hk]; ring
    _ ≤ (i + 1) * P + k * ((i + 1) * D.dd ⟨i, hi⟩) := by gcongr
    _ = (i + 1) * P + (i + 1) * (k * D.dd ⟨i, hi⟩) := by ring
    _ ≤ (i + 1) * P + (i + 1) * Q := by gcongr
    _ = (i + 1) * ((r - 1) * d) := by rw [← mul_add, hsplit]

/-- `∑_{j ≤ i} dⱼ + 2 ≤ (i + 1) d`. -/
private theorem psum_add_two_le (i : ℕ) (hi : i < r) :
    ∑ j ∈ univ.filter (fun j : Fin r => (j : ℕ) ≤ i), D.dd j + 2 ≤ (i + 1) * d := by
  have h2 := D.psum_upper i hi
  have h3 := D.two_mul_le
  have := D.two_le
  set P := ∑ j ∈ univ.filter (fun j : Fin r => (j : ℕ) ≤ i), D.dd j
  by_contra hcon
  push Not at hcon
  have h5 : r * ((i + 1) * d) ≤ r * P + r := by
    have := Nat.mul_le_mul_left r (show (i + 1) * d ≤ P + 1 by omega)
    rwa [Nat.mul_add, mul_one] at this
  have h6 : (i + 1) * ((r - 1) * d) + (i + 1) * d = r * ((i + 1) * d) := by
    conv_rhs => rw [show r = r - 1 + 1 by omega]
    ring
  have h7 : d ≤ (i + 1) * d := Nat.le_mul_of_pos_left d (by omega)
  omega

theorem qq_zero : D.qq 0 = D.dd D.i0 := by
  have h : univ.filter (fun j : Fin r => (j : ℕ) ≤ 0) = {D.i0} := by
    ext j
    simp [i0, Fin.ext_iff]
  rw [qq, h, Finset.sum_singleton, zero_mul, Nat.sub_zero]

/-- `q_{i+1} + d = qᵢ + d_{i+1}`. -/
theorem qq_succ (i : ℕ) (hi : i + 1 < r) : D.qq (i + 1) + d = D.qq i + D.dd ⟨i + 1, hi⟩ := by
  have hP : ∑ j ∈ univ.filter (fun j : Fin r => (j : ℕ) ≤ i + 1), D.dd j =
      ∑ j ∈ univ.filter (fun j : Fin r => (j : ℕ) ≤ i), D.dd j + D.dd ⟨i + 1, hi⟩ := by
    have : univ.filter (fun j : Fin r => (j : ℕ) ≤ i + 1) =
        insert ⟨i + 1, hi⟩ (univ.filter (fun j : Fin r => (j : ℕ) ≤ i)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [this, Finset.sum_insert (by simp), add_comm]
  have h1 := D.psum_lower (i + 1) hi
  have h2 := D.psum_lower i (by omega)
  rw [hP] at h1
  unfold qq
  rw [hP]
  have e : (i + 1) * d = i * d + d := by ring
  omega

theorem qq_last : D.qq (r - 1) = 0 := by
  have h : univ.filter (fun j : Fin r => (j : ℕ) ≤ r - 1) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [qq, h, D.sum_eq, Nat.sub_self]

/-- `qᵢ ≥ 2` before the last step. -/
theorem two_le_qq (i : ℕ) (hi : i + 2 ≤ r) : 2 ≤ D.qq i := by
  have h := D.psum_lower i (by omega)
  unfold qq
  omega

/-- `qᵢ ≤ d - 2`. -/
theorem qq_add_two_le (i : ℕ) (hi : i < r) : D.qq i + 2 ≤ d := by
  have h1 := D.psum_lower i hi
  have h2 := D.psum_add_two_le i hi
  unfold qq
  have e : (i + 1) * d = i * d + d := by ring
  omega

/-- In a middle step, `qᵢ + 2 ≤ dᵢ`. -/
theorem qq_add_two_le_dd (i : Fin r) (h1 : 1 ≤ (i : ℕ)) (h2 : (i : ℕ) + 2 ≤ r) :
    D.qq i + 2 ≤ D.dd i := by
  obtain ⟨k, hk⟩ : ∃ k, (i : ℕ) = k + 1 := ⟨i - 1, by omega⟩
  have hs := D.qq_succ k (by omega)
  have ha := D.qq_add_two_le k (by omega)
  have he : D.dd ⟨k + 1, by omega⟩ = D.dd i := congrArg D.dd (Fin.ext hk.symm)
  rw [he] at hs
  rw [hk]
  omega

/-- The two dimensions of the last step are complementary. -/
theorem qq_add_dd_last : D.qq (r - 2) + D.dd D.last = d := by
  have := D.two_le
  have hs := D.qq_succ (r - 2) (by omega)
  have hlast : D.dd ⟨r - 2 + 1, by omega⟩ = D.dd D.last :=
    congrArg D.dd (Fin.ext (by simp only [last]; omega))
  rw [hlast, show r - 2 + 1 = r - 1 by omega, D.qq_last] at hs
  omega

/-- The last factor has dimension `≥ 3`. -/
theorem three_le_dd_last : 3 ≤ D.dd D.last := by
  obtain ⟨i, hi⟩ := D.three_le
  have : D.dd i ≤ D.dd D.last := D.mono (Fin.le_def.2 (by simp only [last]; omega))
  omega

/-- For `r = 2` the first factor has dimension `≤ d - 3`. -/
theorem dd_i0_add_three_le (hr : r = 2) : D.dd D.i0 + 3 ≤ d := by
  have h1 := D.qq_add_dd_last
  have h2 := D.three_le_dd_last
  rw [show r - 2 = 0 by omega, D.qq_zero] at h1
  omega

/-! ### Cleanliness and the signs of invariant 7 -/

/-- `z` is clean for the faces `σ₀, …, σᵢ`: for each `j ≤ i`, `g⁻¹(z) ∩ σⱼ` is a single point,
in `relint σⱼ`. -/
def IsClean (i : ℕ) (g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ) (z : Fin d → ℝ) : Prop :=
  ∀ j : Fin r, (j : ℕ) ≤ i →
    ∃ u ∈ openFace (D.σ j), g u = z ∧ ∀ u' ∈ face (D.σ j), g u' = z → u' = u

/-- The sign of invariant 7 at `X`: the block sign of the ball's sheet `A` followed by the sheets
`i + 1, …, r - 1` of `f` at `X`. -/
def sigX (i : ℕ) (A : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ) : ℤ :=
  sheetSign (⟨D.qq i, A.linear⟩ :: (List.ofFn D.JX).drop (i + 1))

/-- The sign of invariant 7 at `Y`. -/
def sigY (i : ℕ) (A : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ) : ℤ :=
  sheetSign (⟨D.qq i, A.linear⟩ :: (List.ofFn D.JY).drop (i + 1))

end DisjData

end AdmissiblePrescribable
