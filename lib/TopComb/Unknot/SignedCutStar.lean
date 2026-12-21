module

public import TopComb.Unknot.SignedCutInduct
public import TopComb.Unknot.ColumnPair
public import TopComb.Unknot.LinkBoundary
public import TopComb.Unknot.ConeTrick
public import TopComb.Unknot.Standard
public import TopComb.Unknot.ExpansionInv
public import TopComb.Unknot.CubeForms
public import TopComb.PLMfd.LinkInvariance

@[expose] public section

/-!
# Lemma 1: the star exchange at a zero vertex

Let `v` be a vertex of a triangulated PL `(m+2)`-sphere `M` with link `L`, a PL `(m+1)`-sphere,
and let `h`, `h₁` be affine on the simplices with `h v = 0`, `h₁ v = 1` and the same values at the
other vertices. If `U = {h ≥ 0} ∩ L` is a ball with boundary `{h = 0} ∩ L` and `{h₁ ≥ 0}` is a
ball with boundary `{h₁ = 0}`, then so is `{h ≥ 0}` with boundary `{h = 0}`
(`isSublevelBall_of_starExchange`). This is the induction step of Lemma 1 of the single-ball
proof: inside the closed star `v * L`, `{h ≥ 0}` is the cone `v * U`
and `{h₁ ≥ 0}` is the cone on the sphere `U ∪ G`, where `G` is the zero section of `h₁` over the
complementary ball `V = {h ≤ 0} ∩ L`. A PL homeomorphism `v * U ≅ v * (U ∪ G)`, fixing `U` and
carrying the zero set `v * ∂U` onto `G`, is glued to the identity off the open star.

* `plBoundary_coneSet_of_isPLBall`: the boundary of the cone on a PL ball.
* `exists_plEquiv_coneExchange`: the exchange inside a cone (the model statement).
* `isSublevelBall_of_starExchange`: the exchange in a triangulated sphere.
-/

noncomputable section

open Set Geometry

namespace TopComb

/-! ### The boundary of a cone on a ball -/

section ConeBall

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Boundary points of the cone on a ball**: `t y + (1 − t) x` lies on the boundary of `x * L`
exactly when it is the apex, a point of the base, or over a boundary point of `L`. -/
theorem mem_plBoundary_coneSet_iff_of_mem_Icc {q : ℕ} {L : Set F} (hL : IsPLBallE q L) {x : F}
    (hx : IsConeInjective x L) {y : F} (hy : y ∈ L) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t • y + (1 - t) • x ∈ plBoundary (q + 1) (coneSet x L) ↔
      t = 0 ∨ t = 1 ∨ y ∈ plBoundary q L := by
  set l := Fin.last (q + 1)
  set Bd := stdFace (Finset.univ.erase l)
  have hBd : IsPLBallE q Bd := by
    show IsPLBallE q (stdFace (Finset.univ.erase l))
    rw [← realizedCoords_simplex]
    exact isPLBall_realizedCoords_simplex (by simp [l])
  obtain ⟨e₀⟩ := hBd
  obtain ⟨e⟩ := hL
  set g : PLEquiv Bd L := e₀.symm.trans e
  let hlin : (Fin (q + 2) → ℝ) →ᴬ[ℝ] ℝ :=
    (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (q + 2) => ℝ) l)).toContinuousAffineMap
  obtain ⟨Φ, hΦ⟩ := exists_plEquiv_coneSet_of_model stdFace_univ_eq_cone_facet
    (isCell_stdFace _).isCompactPolyhedron (isCell_stdFace _).2
    (TauCeti.isPLOn_continuousAffineMap hlin univ) (fun y hy t _ => by
      have hyl : y l = 0 := (mem_stdFace_iff.1 hy).2.2 l (by simp [l])
      simp [hlin, hyl, l]) g hx
  set f := g.toHomeomorph.symm ⟨y, hy⟩
  have hgf : (g.toHomeomorph f : F) = y := by simp [f]
  set b : Fin (q + 2) → ℝ := Pi.single l 1
  set p := b + t • ((f : Fin (q + 2) → ℝ) - b)
  have hp : p ∈ stdFace (Finset.univ : Finset (Fin (q + 2))) := by
    rw [stdFace_univ_eq_cone_facet]
    exact ⟨f, f.2, t, ht, rfl⟩
  have hΦp : (Φ.toHomeomorph ⟨p, hp⟩ : F) = t • y + (1 - t) • x := by
    rw [hΦ f f.2 t ht hp, hgf]
  have h1 := Φ.image_plBoundary (isPLBall_stdFace_univ q) ⟨p, hp⟩
  rw [hΦp] at h1
  rw [h1]
  change p ∈ _ ↔ _
  have hfl : (f : Fin (q + 2) → ℝ) l = 0 := (mem_stdFace_iff.1 f.2).2.2 l (by simp [l])
  have hcoord : ∀ i, p i = 0 ↔
      (i = l ∧ t = 1) ∨ (i ≠ l ∧ (t = 0 ∨ (f : Fin (q + 2) → ℝ) i = 0)) := by
    intro i
    by_cases hi : i = l
    · subst hi
      simp only [p, b, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, hfl,
        smul_eq_mul, ne_eq, not_true_eq_false, false_and, or_false, true_and]
      constructor <;> intro h <;> linarith
    · simp only [p, b, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_of_ne hi,
        smul_eq_mul, sub_zero, zero_add, ne_eq, hi, not_false_eq_true, true_and, false_and,
        false_or, mul_eq_zero]
  have hl0 : (0 : Fin (q + 2)) ≠ l := by simp [l, Fin.ext_iff]
  have h2 : (∃ i, p i = 0) ↔ t = 0 ∨ t = 1 ∨ ∃ i, i ≠ l ∧ (f : Fin (q + 2) → ℝ) i = 0 := by
    simp only [hcoord]
    constructor
    · rintro ⟨i, ⟨-, h⟩ | ⟨hi, h | h⟩⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨i, hi, h⟩)
    · rintro (h | h | ⟨i, hi, h⟩)
      · exact ⟨0, Or.inr ⟨hl0, Or.inl h⟩⟩
      · exact ⟨l, Or.inl ⟨rfl, h⟩⟩
      · exact ⟨i, Or.inr ⟨hi, Or.inr h⟩⟩
  rw [mem_plBoundary_stdFace_iff hp, h2, ← mem_plBoundary_facet_iff f.2, ← hgf,
    g.image_plBoundary ⟨e₀⟩ f]

/-- **The boundary of the cone on a PL ball** is the base together with the cone on the boundary of
the base. -/
theorem plBoundary_coneSet_of_isPLBall {q : ℕ} {L : Set F} (hL : IsPLBallE (q + 1) L) {x : F}
    (hx : IsConeInjective x L) :
    plBoundary (q + 2) (coneSet x L) = L ∪ coneSet x (plBoundary (q + 1) L) := by
  obtain ⟨y₀, hy₀⟩ := hL.isPLSphere_plBoundary.nonempty
  ext z
  constructor
  · intro hz
    obtain ⟨y, hy, t, ht, rfl⟩ := plBoundary_subset _ _ hz
    rcases (mem_plBoundary_coneSet_iff_of_mem_Icc hL hx hy ht).1 hz with rfl | rfl | hyb
    · exact Or.inr ⟨y₀, hy₀, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    · exact Or.inl (by simpa using hy)
    · exact Or.inr ⟨y, hyb, t, ht, rfl⟩
  · rintro (hz | ⟨y, hy, t, ht, rfl⟩)
    · have := (mem_plBoundary_coneSet_iff_of_mem_Icc hL hx hz ⟨zero_le_one, le_rfl⟩).2
        (Or.inr (Or.inl rfl))
      simpa using this
    · exact (mem_plBoundary_coneSet_iff_of_mem_Icc hL hx (plBoundary_subset _ _ hy) ht).2
        (Or.inr (Or.inr hy))

omit [FiniteDimensional ℝ F] in
/-- A point of `L` in the cone on `L' ⊆ L` lies in `L'`. -/
theorem IsConeInjective.mem_of_mem_coneSet {x : F} {L L' : Set F} (hx : IsConeInjective x L)
    (hL' : L' ⊆ L) {y : F} (hy : y ∈ L) (hy' : y ∈ coneSet x L') : y ∈ L' := by
  obtain ⟨y', hy'L, t, ht, hyt⟩ := hy'
  rcases hx y hy y' (hL' hy'L) 1 ⟨zero_le_one, le_rfl⟩ t ht (by rw [← hyt]; simp) with
    ⟨h0, -⟩ | ⟨-, rfl⟩
  · exact absurd h0 one_ne_zero
  · exact hy'L

omit [FiniteDimensional ℝ F] in
/-- The identity between equal sets, as a PL homeomorphism. -/
def plEquivOfEq {X Y : Set F} (h : X = Y) : PLEquiv X Y :=
  PLEquiv.ofInverse id id (TauCeti.isPLOn_id X) (TauCeti.isPLOn_id Y) (fun _ hx => h ▸ hx)
    (fun _ hy => h ▸ hy) (fun _ _ => rfl) (fun _ _ => rfl)

omit [FiniteDimensional ℝ F] in
theorem plEquivOfEq_apply {X Y : Set F} (h : X = Y) (x : X) :
    ((plEquivOfEq h).toHomeomorph x : F) = x := rfl

end ConeBall

/-! ### The exchange inside a cone -/

section ConeModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The star exchange in a cone.** Let `L` be a PL `(m+1)`-sphere seen injectively from `v`, and
let `h`, `h₁` be given on the cone `v * L` by `h (t y + (1 − t) v) = t h y` and
`h₁ (t y + (1 − t) v) = t h y + 1 − t`. If `U = {h ≥ 0} ∩ L` and `V = {h ≤ 0} ∩ L` are PL balls
with common boundary `{h = 0} ∩ L`, there is a PL homeomorphism from `{h ≥ 0}` onto `{h₁ ≥ 0}`
in the cone, fixing the points of `L` and carrying `{h = 0}` onto `{h₁ = 0}`. -/
theorem exists_plEquiv_coneExchange {m : ℕ} {v : E} {L : Set E} {h h₁ : E → ℝ}
    (hLp : IsCompactPolyhedron L) (hvL : v ∉ L) (hi : IsConeInjective v L)
    (hL : IsPLSphere (m + 1) L)
    (hray : ∀ y ∈ L, ∀ t ∈ Icc (0 : ℝ) 1, h (t • y + (1 - t) • v) = t * h y)
    (hray₁ : ∀ y ∈ L, ∀ t ∈ Icc (0 : ℝ) 1, h₁ (t • y + (1 - t) • v) = t * h y + (1 - t))
    (hpl₁ : TauCeti.IsPLOn h₁ (coneSet v L))
    (hU : IsPLBallE (m + 1) {y ∈ L | 0 ≤ h y})
    (hUb : plBoundary (m + 1) {y ∈ L | 0 ≤ h y} = {y ∈ L | h y = 0})
    (hV : IsPLBallE (m + 1) {y ∈ L | h y ≤ 0})
    (hVb : plBoundary (m + 1) {y ∈ L | h y ≤ 0} = {y ∈ L | h y = 0}) :
    IsCompactPolyhedron {x ∈ coneSet v L | 0 ≤ h x} ∧
    ∃ Φ : PLEquiv {x ∈ coneSet v L | 0 ≤ h x} {x ∈ coneSet v L | 0 ≤ h₁ x},
      (∀ x : {x ∈ coneSet v L | 0 ≤ h x}, (x : E) ∈ L → (Φ.toHomeomorph x : E) = x) ∧
      ∀ x : {x ∈ coneSet v L | 0 ≤ h x}, h x = 0 ↔ h₁ (Φ.toHomeomorph x) = 0 := by
  classical
  set U := {y ∈ L | 0 ≤ h y} with hUdef
  set V := {y ∈ L | h y ≤ 0} with hVdef
  set S := {y ∈ L | h y = 0} with hSdef
  have hUL : U ⊆ L := fun y hy => hy.1
  have hVL : V ⊆ L := fun y hy => hy.1
  have hSL : S ⊆ L := fun y hy => hy.1
  have hSU : S ⊆ U := fun y hy => ⟨hy.1, hy.2.ge⟩
  have hSV : S ⊆ V := fun y hy => ⟨hy.1, hy.2.le⟩
  have hcone : ∀ {L' : Set E}, L' ⊆ L → IsConeInjective v L' := fun hL' y hy y' hy' =>
    hi y (hL' hy) y' (hL' hy')
  have hconeMono : ∀ {L' : Set E}, L' ⊆ L → coneSet v L' ⊆ coneSet v L :=
    fun hL' _ ⟨y, hy, t, ht, hx⟩ => ⟨y, hL' hy, t, ht, hx⟩
  have hLcone : L ⊆ coneSet v L := fun y hy => ⟨y, hy, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have hUp : IsCompactPolyhedron U := hU.isCompactPolyhedron'
  have hVp : IsCompactPolyhedron V := hV.isCompactPolyhedron'
  have hSsph : IsPLSphere m S := hUb ▸ hU.isPLSphere_plBoundary
  /- The zero section `σ` over `L`: `σ y = c y • y + (1 - c y) • v`. -/
  set c : E → ℝ := fun y => (1 - min (h y) 0)⁻¹ with hcdef
  have hden : ∀ y, 1 ≤ 1 - min (h y) 0 := fun y => by linarith [min_le_right (h y) 0]
  have hc0 : ∀ y, 0 < c y := fun y => inv_pos.2 (by linarith [hden y])
  have hc1 : ∀ y, c y ≤ 1 := fun y => inv_le_one_of_one_le₀ (hden y)
  have hcI : ∀ y, c y ∈ Icc (0 : ℝ) 1 := fun y => ⟨(hc0 y).le, hc1 y⟩
  have hcU : ∀ y, 0 ≤ h y → c y = 1 := fun y hy => by simp [hcdef, min_eq_right hy]
  have hcV : ∀ y, h y ≤ 0 → c y * (1 - h y) = 1 := fun y hy => by
    simp only [hcdef, min_eq_left hy]
    exact inv_mul_cancel₀ (by linarith)
  have hrc : ∀ y, ∀ r ∈ Icc (0 : ℝ) 1, r * c y ∈ Icc (0 : ℝ) 1 := fun y r hr =>
    ⟨mul_nonneg hr.1 (hc0 y).le, by nlinarith [hr.1, hr.2, hc0 y, hc1 y]⟩
  set σ : E → E := fun y => c y • y + (1 - c y) • v with hσdef
  have hcomb : ∀ y (r : ℝ), r • σ y + (1 - r) • v = (r * c y) • y + (1 - r * c y) • v :=
    fun y r => by simp only [hσdef]; module
  have hσU : ∀ y, 0 ≤ h y → σ y = y := fun y hy => by simp [hσdef, hcU y hy]
  have hh₁σV : ∀ y ∈ V, h₁ (σ y) = 0 := fun y hy => by
    rw [hray₁ y hy.1 _ (hcI y)]
    linear_combination (-1 : ℝ) * hcV y hy.2
  set G := σ '' V with hGdef
  set L₂ := σ '' L with hL₂def
  have hGL₂ : G ⊆ L₂ := image_mono hVL
  have hUL₂ : U ⊆ L₂ := fun y hy => ⟨y, hy.1, hσU y hy.2⟩
  have hSG : S ⊆ G := fun y hy => ⟨y, hSV hy, hσU y hy.2.ge⟩
  have hGV : G ⊆ coneSet v V := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy, c y, hcI y, rfl⟩
  have hL₂eq : L₂ = U ∪ G := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      by_cases h0 : 0 ≤ h y
      · exact Or.inl (by rw [hσU y h0]; exact ⟨hy, h0⟩)
      · exact Or.inr ⟨y, ⟨hy, (not_le.1 h0).le⟩, rfl⟩
    · rintro (hx | hx)
      · exact hUL₂ hx
      · exact hGL₂ hx
  /- The section is cone-injective, misses `v`, and projects onto `L`. -/
  have hiL₂ : IsConeInjective v L₂ := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ t ht t' ht' heq
    rw [hcomb, hcomb] at heq
    rcases hi y hy y' hy' _ (hrc y t ht) _ (hrc y' t' ht') heq with ⟨h1, h2⟩ | ⟨h1, rfl⟩
    · exact .inl ⟨(mul_eq_zero.1 h1).resolve_right (hc0 y).ne',
        (mul_eq_zero.1 h2).resolve_right (hc0 y').ne'⟩
    · exact .inr ⟨mul_right_cancel₀ (hc0 y).ne' h1, rfl⟩
  have hvL₂ : v ∉ L₂ := by
    rintro ⟨y, hy, hyv⟩
    have h1 : c y • (y - v) = σ y - v := by simp only [hσdef]; module
    rw [hyv, sub_self] at h1
    exact hvL ((sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left (hc0 y).ne')) ▸ hy)
  have hL₂sub : L₂ ⊆ coneSet v L := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy, c y, hcI y, rfl⟩
  have hsurj : ∀ y ∈ L, ∃ x ∈ L₂, IsRadial v L x y := fun y hy =>
    ⟨σ y, ⟨y, hy, rfl⟩, hy, c y, ⟨hc0 y, hc1 y⟩, rfl⟩
  /- Polyhedra. -/
  have hGeq : G = coneSet v V ∩ h₁ ⁻¹' {0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hGV ⟨y, hy, rfl⟩, hh₁σV y hy⟩
    · rintro ⟨⟨y, hy, t, ht, rfl⟩, hx0⟩
      have h0 : t * h y + (1 - t) = 0 :=
        (hray₁ y hy.1 t ht).symm.trans (Set.mem_singleton_iff.1 hx0)
      have h2 : t * (1 - h y) = 1 := by linear_combination (-1 : ℝ) * h0
      have hpos : 0 < 1 - h y := by linarith [hy.2]
      have htc : t = c y := mul_right_cancel₀ hpos.ne' (h2.trans (hcV y hy.2).symm)
      exact ⟨y, hy, by rw [htc]⟩
  have hGp : IsCompactPolyhedron G := by
    rw [hGeq]
    have h0 : IsCompactPolyhedron ({0} : Set ℝ) := by
      have := isCompactPolyhedron_Icc (0 : ℝ) 0
      rwa [Set.Icc_self] at this
    exact (isCompactPolyhedron_coneSet hVp).inter_preimage (hpl₁.mono (hconeMono hVL)) h0
  have hL₂p : IsCompactPolyhedron L₂ := hL₂eq ▸ hUp.union hGp
  have hLL₂ : L ∩ L₂ = U := by
    ext x
    constructor
    · rintro ⟨hxL, y, hy, rfl⟩
      rcases hi (σ y) hxL y hy 1 ⟨zero_le_one, le_rfl⟩ (c y) (hcI y) (by simp [hσdef]) with
        ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact absurd h1 one_ne_zero
      · have hy0 : 0 ≤ h y := by
          by_contra hneg
          have := hcV y (not_le.1 hneg).le
          rw [← h1] at this
          linarith [not_le.1 hneg]
        exact ⟨hxL, by rw [h2]; exact hy0⟩
    · intro hx
      exact ⟨hx.1, hUL₂ hx⟩
  have hLY : L ∩ coneSet v V = V :=
    subset_antisymm (fun x hx => hi.mem_of_mem_coneSet hVL hx.1 hx.2)
      (fun x hx => ⟨hVL hx, x, hx, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩)
  have hY₁ : coneSet v L ∩ coneSet v V = coneSet v (L ∩ coneSet v V) := by
    rw [hLY]
    exact inter_eq_right.2 (hconeMono hVL)
  have hL₂Y : L₂ ∩ coneSet v V = G := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hxV⟩
      by_cases h0 : h y ≤ 0
      · exact ⟨y, ⟨hy, h0⟩, rfl⟩
      · exfalso
        rw [hσU y (not_le.1 h0).le] at hxV
        exact h0 (hi.mem_of_mem_coneSet hVL hy hxV).2
    · intro hx
      exact ⟨hGL₂ hx, hGV hx⟩
  /- The pseudo-radial map `L₂ ≅ L`, fixing `U` and carrying `G` onto `V`. -/
  obtain ⟨e, he1, he2⟩ := exists_plEquiv_section_fix hLp hL₂p hvL hvL₂ hi hiL₂ hL₂sub hsurj
    (hLL₂ ▸ hUp) hY₁ (hL₂Y ▸ hGp)
  have hL₂sph : IsPLSphere (m + 1) L₂ := hL.of_plEquiv e.symm
  have heU : ∀ x : L₂, (x : E) ∈ U → (e.toHomeomorph x : E) = x := fun x hx => he1 x (hUL hx)
  have heinvU : ∀ x : L₂, (e.toHomeomorph x : E) ∈ U → (x : E) ∈ U := by
    intro x hx
    have hz : (e.toHomeomorph x : E) ∈ L₂ := hUL₂ hx
    have h1 := heU ⟨_, hz⟩ hx
    have hinj : (⟨_, hz⟩ : L₂) = x := e.toHomeomorph.injective (Subtype.ext h1)
    rw [← hinj]
    exact hx
  have heGV : e.MapsPair G V := fun x => by
    constructor
    · intro hx
      have h1 : (x : E) ∈ coneSet v V :=
        (he2 x).1 ⟨_, hx, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩
      exact hL₂Y ▸ ⟨x.2, h1⟩
    · intro hx
      have h1 := (he2 x).2 (hGV hx)
      exact hLY ▸ ⟨(e.toHomeomorph x).2, h1⟩
  set eG : PLEquiv G V := e.restrictPair hGL₂ hVL heGV
  have hGball : IsPLBallE (m + 1) G := hV.of_plEquiv eG.symm
  have hGb : plBoundary (m + 1) G = S := by
    ext x
    constructor
    · intro hx
      have hxG : x ∈ G := plBoundary_subset _ _ hx
      have h1 := (eG.image_plBoundary hGball ⟨x, hxG⟩).2 hx
      rw [hVb, PLEquiv.restrictPair_apply] at h1
      have hxU := heinvU ⟨x, hGL₂ hxG⟩ (hSU h1)
      rw [heU ⟨x, hGL₂ hxG⟩ hxU] at h1
      exact h1
    · intro hx
      refine (eG.image_plBoundary hGball ⟨x, hSG hx⟩).1 ?_
      rw [hVb, PLEquiv.restrictPair_apply, heU ⟨x, hGL₂ (hSG hx)⟩ (hSU hx)]
      exact hx
  /- The balls and their boundaries. -/
  have hB₂ : IsPLBallE (m + 2) (coneSet v L₂) := hL₂sph.isPLBall_coneSet hiL₂
  have hB₂b : plBoundary (m + 2) (coneSet v L₂) = L₂ := plBoundary_coneSet hL₂sph hiL₂
  have hB₁ : IsPLBallE (m + 2) (coneSet v U) := hU.isPLBall_coneSet (hcone hUL)
  have hB₁b : plBoundary (m + 2) (coneSet v U) = U ∪ coneSet v S := by
    rw [plBoundary_coneSet_of_isPLBall hU (hcone hUL), hUb]
  have hF : IsPLBallE (m + 1) (coneSet v S) := hSsph.isPLBall_coneSet (hcone hSL)
  have hFb : plBoundary (m + 1) (coneSet v S) = S := plBoundary_coneSet hSsph (hcone hSL)
  have hUS : ∀ x ∈ U, x ∈ coneSet v S → x ∈ S := fun x hx hxF =>
    hi.mem_of_mem_coneSet hSL hx.1 hxF
  have hUG : ∀ x ∈ U, x ∈ G → x ∈ S := fun x hx hxG =>
    ⟨hx.1, le_antisymm (hi.mem_of_mem_coneSet hVL hx.1 (hGV hxG)).2 hx.2⟩
  have hSF : S ⊆ coneSet v S := fun y hy => ⟨y, hy, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  /- `κ : v * S ≅ G` rel `S`, then `θ : U ∪ v * S ≅ U ∪ G`, then the extension over the balls. -/
  obtain ⟨κ, hκ⟩ := PLEquiv.exists_extend_plBoundary hF hGball (plEquivOfEq (hFb.trans hGb.symm))
  have hκS : ∀ x (hx : x ∈ coneSet v S), x ∈ S → (κ.toHomeomorph ⟨x, hx⟩ : E) = x :=
    fun x _ hxS => (hκ x (by rw [hFb]; exact hxS)).trans rfl
  obtain ⟨θ, hθU, hθF⟩ := PLEquiv.exists_union hUp hF.isCompactPolyhedron' (PLEquiv.refl U) κ
    (fun x h₁ h₂ => (hκS x h₂ (hUS x h₁ h₂)).symm)
    (fun y hy => ⟨y, hy.1, hSF (hUG y hy.1 hy.2), rfl⟩)
  obtain ⟨Φ₀, hΦ₀⟩ := PLEquiv.exists_extend_plBoundary hB₁ hB₂
    (θ.cast hB₁b.symm (hB₂b.trans hL₂eq).symm)
  have hΦ₀b : ∀ x (hx : x ∈ coneSet v U) (hxb : x ∈ U ∪ coneSet v S),
      (Φ₀.toHomeomorph ⟨x, hx⟩ : E) = θ.toHomeomorph ⟨x, hxb⟩ := fun x hx hxb => by
    have h1 := hΦ₀ x (hB₁b ▸ hxb)
    rw [PLEquiv.cast_apply] at h1
    exact h1
  /- The two sublevel sets in the cone. -/
  obtain ⟨u₀, hu₀⟩ := hSsph.nonempty
  have hN : {x ∈ coneSet v L | 0 ≤ h x} = coneSet v U := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, t, ht, rfl⟩, h0⟩
      rw [hray y hy t ht] at h0
      rcases ht.1.eq_or_lt with rfl | htpos
      · exact ⟨u₀, hSU hu₀, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
      · exact ⟨y, ⟨hy, (mul_nonneg_iff_of_pos_left htpos).1 h0⟩, t, ht, rfl⟩
    · rintro ⟨y, hy, t, ht, rfl⟩
      exact ⟨⟨y, hy.1, t, ht, rfl⟩, by rw [hray y hy.1 t ht]; exact mul_nonneg ht.1 hy.2⟩
  have hN₁ : {x ∈ coneSet v L | 0 ≤ h₁ x} = coneSet v L₂ := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, t, ht, rfl⟩, h0⟩
      rw [hray₁ y hy t ht] at h0
      refine ⟨σ y, ⟨y, hy, rfl⟩, t / c y, ⟨div_nonneg ht.1 (hc0 y).le, ?_⟩, ?_⟩
      · rw [div_le_one (hc0 y)]
        by_cases hy0 : 0 ≤ h y
        · rw [hcU y hy0]; exact ht.2
        · have hv := hcV y (not_le.1 hy0).le
          have hpos : 0 < 1 - h y := by linarith [not_le.1 hy0]
          refine le_of_mul_le_mul_right ?_ hpos
          rw [hv]
          linear_combination h0
      · rw [hcomb, div_mul_cancel₀ t (hc0 y).ne']
    · rintro ⟨_, ⟨y, hy, rfl⟩, r, hr, rfl⟩
      rw [hcomb]
      refine ⟨⟨y, hy, r * c y, hrc y r hr, rfl⟩, ?_⟩
      rw [hray₁ y hy _ (hrc y r hr)]
      by_cases hy0 : 0 ≤ h y
      · rw [hcU y hy0, mul_one]
        nlinarith [mul_nonneg hr.1 hy0, hr.2]
      · have hv := hcV y (not_le.1 hy0).le
        have h1 : r * c y * h y + (1 - r * c y) = 1 - r * (c y * (1 - h y)) := by ring
        rw [h1, hv]
        linarith [hr.2]
  /- The zero sets. -/
  have hZ1 : ∀ x ∈ coneSet v U, h x = 0 ↔ x ∈ coneSet v S := by
    rintro _ ⟨y, hy, t, ht, rfl⟩
    constructor
    · intro h0
      rw [hray y hy.1 t ht] at h0
      rcases mul_eq_zero.1 h0 with rfl | hy0
      · exact ⟨u₀, hu₀, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
      · exact ⟨y, ⟨hy.1, hy0⟩, t, ht, rfl⟩
    · rintro ⟨z, hz, t', ht', hzt⟩
      rw [hzt, hray z hz.1 t' ht', hz.2, mul_zero]
  have hZ2 : ∀ x ∈ coneSet v L₂, h₁ x = 0 ↔ x ∈ G := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, r, hr, rfl⟩
    constructor
    · intro h0
      rw [hcomb, hray₁ y hy _ (hrc y r hr)] at h0
      by_cases hy0 : 0 ≤ h y
      · rw [hcU y hy0, mul_one] at h0
        have hr1 : r = 1 := by nlinarith [mul_nonneg hr.1 hy0, hr.2]
        subst hr1
        have hhy : h y = 0 := by linarith
        simp only [one_smul, sub_self, zero_smul, add_zero]
        exact ⟨y, ⟨hy, hhy.le⟩, rfl⟩
      · have hv := hcV y (not_le.1 hy0).le
        have h1 : r * c y * h y + (1 - r * c y) = 1 - r * (c y * (1 - h y)) := by ring
        rw [h1, hv] at h0
        have hr1 : r = 1 := by linarith
        subst hr1
        simp only [one_smul, sub_self, zero_smul, add_zero]
        exact ⟨y, ⟨hy, (not_le.1 hy0).le⟩, rfl⟩
    · rintro ⟨y', hy', hσ⟩
      rw [← hσ]
      exact hh₁σV y' hy'
  have hZ3 : ∀ x (hx : x ∈ coneSet v U),
      (Φ₀.toHomeomorph ⟨x, hx⟩ : E) ∈ G ↔ x ∈ coneSet v S := by
    intro x hx
    constructor
    · intro hG
      have hb₂ : (Φ₀.toHomeomorph ⟨x, hx⟩ : E) ∈ plBoundary (m + 2) (coneSet v L₂) := by
        rw [hB₂b]; exact hGL₂ hG
      have hb₁ : x ∈ plBoundary (m + 2) (coneSet v U) := (Φ₀.image_plBoundary hB₁ ⟨x, hx⟩).1 hb₂
      rw [hB₁b] at hb₁
      rw [hΦ₀b x hx hb₁] at hG
      rcases hb₁ with hxU | hxF
      · rw [hθU x hxU] at hG
        exact hSF (hUG x hxU hG)
      · exact hxF
    · intro hxF
      rw [hΦ₀b x hx (Or.inr hxF), hθF x hxF]
      exact (κ.toHomeomorph ⟨x, hxF⟩).2
  /- Conclusion. -/
  refine ⟨hN ▸ isCompactPolyhedron_coneSet hUp, Φ₀.cast hN.symm hN₁.symm, fun x hxL => ?_,
    fun x => ?_⟩
  · have hxU : (x : E) ∈ U := ⟨hxL, x.2.2⟩
    rw [PLEquiv.cast_apply, hΦ₀b x _ (Or.inl hxU), hθU x hxU]
    rfl
  · have hx : (x : E) ∈ coneSet v U := hN ▸ x.2
    rw [PLEquiv.cast_apply, hZ1 x hx, hZ2 _ (Φ₀.toHomeomorph _).2]
    exact (hZ3 x hx).symm

end ConeModel

/-! ### The exchange in a triangulated sphere -/

section Simplicial

variable {s : ℕ} {T : SimplicialComplex ℝ (Fin s → ℝ)} {v : Fin s → ℝ}

/-- A function affine on the simplices is affine along the segments from a vertex to its link. -/
theorem apply_combo_of_mem_faceLink {ψ : (Fin s → ℝ) → ℝ}
    (hψ : ∀ t ∈ T.faces, ∃ g : (Fin s → ℝ) →ᵃ[ℝ] ℝ,
      EqOn ψ g (convexHull ℝ (t : Set (Fin s → ℝ))))
    {y : Fin s → ℝ} (hy : y ∈ (faceLink T {v}).space) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ψ (t • y + (1 - t) • v) = t * ψ y + (1 - t) * ψ v := by
  obtain ⟨τ, hτ, hyτ⟩ := SimplicialComplex.mem_space_iff.1 hy
  obtain ⟨g, hg⟩ := hψ _ (IsFullIn.insert_mem_faces hτ)
  have hy' : y ∈ convexHull ℝ ((insert v τ : Finset _) : Set (Fin s → ℝ)) :=
    convexHull_mono (by simp [Set.subset_insert]) hyτ
  have hv' : v ∈ convexHull ℝ ((insert v τ : Finset _) : Set (Fin s → ℝ)) :=
    subset_convexHull ℝ _ (by simp)
  have hc : t • y + (1 - t) • v ∈ convexHull ℝ ((insert v τ : Finset _) : Set (Fin s → ℝ)) :=
    convex_convexHull ℝ _ hy' hv' ht.1 (sub_nonneg.2 ht.2) (by ring)
  rw [hg hc, hg hy', hg hv', Convex.combo_affine_apply (by ring)]
  simp [smul_eq_mul]

/-- The link lies in the subcomplex of the simplices without `v`. -/
theorem faceLink_space_subset_restrict :
    (faceLink T {v}).space ⊆ (T.restrict ({v}ᶜ : Set (Fin s → ℝ))).space := by
  intro x hx
  obtain ⟨τ, ⟨hτ, hd, -⟩, hxτ⟩ := SimplicialComplex.mem_space_iff.1 hx
  refine SimplicialComplex.mem_space_iff.2 ⟨τ, SimplicialComplex.mem_restrict_faces.2 ⟨hτ, ?_⟩,
    hxτ⟩
  intro w hw hwv
  rw [Set.mem_singleton_iff.1 hwv] at hw
  exact Finset.disjoint_singleton_right.1 hd hw

/-- The closed star and the simplices without `v` cover `|T|`. -/
theorem space_subset_faceStar_union :
    T.space ⊆ (faceStar T {v}).space ∪ (T.restrict ({v}ᶜ : Set (Fin s → ℝ))).space := by
  intro x hx
  obtain ⟨σ, hσ, hxσ⟩ := SimplicialComplex.mem_space_iff.1 hx
  by_cases hvσ : v ∈ σ
  · refine Or.inl (SimplicialComplex.mem_space_iff.2 ⟨σ, ⟨hσ, ?_⟩, hxσ⟩)
    rwa [Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 hvσ)]
  · refine Or.inr (SimplicialComplex.mem_space_iff.2
      ⟨σ, SimplicialComplex.mem_restrict_faces.2 ⟨hσ, fun w hw hwv => ?_⟩, hxσ⟩)
    rw [Set.mem_singleton_iff.1 hwv] at hw
    exact hvσ hw

/-- The closed star meets the simplices without `v` in the link. -/
theorem faceStar_inter_restrict_subset :
    (faceStar T {v}).space ∩ (T.restrict ({v}ᶜ : Set (Fin s → ℝ))).space ⊆
      (faceLink T {v}).space := by
  rintro x ⟨hx₁, hx₂⟩
  obtain ⟨ρ, ⟨-, hρv⟩, hxρ⟩ := SimplicialComplex.mem_space_iff.1 hx₁
  obtain ⟨σ, hσ, hxσ⟩ := SimplicialComplex.mem_space_iff.1 hx₂
  obtain ⟨hσT, hσv⟩ := SimplicialComplex.mem_restrict_faces.1 hσ
  have hvσ : v ∉ σ := fun h => hσv (Finset.mem_coe.2 h) rfl
  have hx' : x ∈ convexHull ℝ ((ρ ∪ {v} : Finset _) : Set (Fin s → ℝ)) :=
    convexHull_mono (by simp) hxρ
  have hxτ : x ∈ convexHull ℝ ((σ ∩ (ρ ∪ {v}) : Finset _) : Set (Fin s → ℝ)) := by
    have := T.inter_subset_convexHull hσT hρv ⟨hxσ, hx'⟩
    simpa [Finset.coe_inter, Finset.coe_union] using this
  have hτne : (σ ∩ (ρ ∪ {v})).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h] at hxτ
    simp at hxτ
  refine SimplicialComplex.mem_space_iff.2 ⟨σ ∩ (ρ ∪ {v}),
    ⟨T.down_closed hσT Finset.inter_subset_left hτne,
      Finset.disjoint_singleton_right.2 fun h => hvσ (Finset.mem_inter.1 h).1, ?_⟩, hxτ⟩
  exact T.down_closed hρv (Finset.union_subset Finset.inter_subset_right
    Finset.subset_union_right) (hτne.mono Finset.subset_union_left)

/-- **A ball sublevel set is a PL ball with the level set as boundary.** -/
theorem IsSublevelBall.isPLBallE_and {m : ℕ} {M : Set (Fin s → ℝ)} {ψ : (Fin s → ℝ) → ℝ}
    {ε : ℝ} (h : IsSublevelBall m M ψ ε) :
    IsPLBallE m {x ∈ M | ψ x ≤ ε} ∧ plBoundary m {x ∈ M | ψ x ≤ ε} = {x ∈ M | ψ x = ε} := by
  obtain ⟨g, hg, hi, him, hlev⟩ := h
  let e := PLEquiv.ofInjOn' (isCell_closedBall m).isCompactPolyhedron hg.isPLOn hi him
  have ev (x : Metric.closedBall (0 : Fin m → ℝ) 1) : (e.toHomeomorph x : Fin s → ℝ) = g x :=
    PLEquiv.ofInjOn'_apply _ _ _ _ _
  refine ⟨(isPLBall_closedBall m).of_plEquiv e, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨z, hz, rfl⟩ := him.ge (plBoundary_subset _ _ hx)
    rw [← ev ⟨z, hz⟩, e.image_plBoundary (isPLBall_closedBall m), plBoundary_closedBall] at hx
    exact ⟨(him ▸ mem_image_of_mem g hz : g z ∈ {x ∈ M | ψ x ≤ ε}).1, (hlev z hz).2 hx⟩
  · rintro ⟨hxM, hx⟩
    obtain ⟨z, hz, rfl⟩ := him.ge ⟨hxM, hx.le⟩
    rw [← ev ⟨z, hz⟩, e.image_plBoundary (isPLBall_closedBall m), plBoundary_closedBall]
    exact (hlev z hz).1 hx

/-- **The star exchange at a vertex.** Let `v` be a vertex of a finite triangulation `T` of `M`
whose link is a PL `(m+1)`-sphere, and let `h`, `h₁` be affine on the simplices of `T`, with
`h v = 0`, `h₁ v = 1`, the same values at the other vertices, and `h ≤ 1`. If `{h ≥ 0}` meets the
link in a ball with boundary `{h = 0}`, and `{h₁ ≥ 0}` is a PL `(m+2)`-ball with boundary
`{h₁ = 0}`, then `{h ≥ 0}` is a PL `(m+2)`-ball with boundary `{h = 0}`. -/
theorem isSublevelBall_of_starExchange {m : ℕ} {M : Set (Fin s → ℝ)} (hT : Triangulates T M)
    (hv : v ∈ T.vertices) (hLk : IsPLSphere (m + 1) (faceLink T {v}).space)
    {h h₁ : (Fin s → ℝ) → ℝ}
    (haff : ∀ t ∈ T.faces, ∃ g : (Fin s → ℝ) →ᵃ[ℝ] ℝ,
      EqOn h g (convexHull ℝ (t : Set (Fin s → ℝ))))
    (haff₁ : ∀ t ∈ T.faces, ∃ g : (Fin s → ℝ) →ᵃ[ℝ] ℝ,
      EqOn h₁ g (convexHull ℝ (t : Set (Fin s → ℝ))))
    (hv0 : h v = 0) (hv1 : h₁ v = 1) (hvert : ∀ w ∈ T.vertices, w ≠ v → h₁ w = h w)
    (hle : ∀ x ∈ M, h x ≤ 1)
    (hU : IsSublevelBall (m + 1) (faceLink T {v}).space (fun x => -h x) 0)
    (hN₁ : IsSublevelBall (m + 2) M (fun x => -h₁ x) 0) :
    IsSublevelBall (m + 2) M (fun x => -h x) 0 := by
  classical
  obtain ⟨hTf, rfl⟩ := hT
  set L := (faceLink T {v}).space with hLdef
  set X := (T.restrict ({v}ᶜ : Set (Fin s → ℝ))).space with hXdef
  have hSt : (faceStar T {v}).space = coneSet v L := space_faceStar_singleton hv hLk.nonempty
  have hLp : IsCompactPolyhedron L := ⟨faceLink T {v}, finite_faces_faceLink hTf _, rfl⟩
  have hXp : IsCompactPolyhedron X :=
    ⟨T.restrict ({v}ᶜ : Set (Fin s → ℝ)),
      hTf.subset fun _ ht => (SimplicialComplex.mem_restrict_faces.1 ht).1, rfl⟩
  have hStT : coneSet v L ⊆ T.space := hSt ▸ SimplicialComplex.space_mono (faceStar_le T _)
  have hXT : X ⊆ T.space := SimplicialComplex.space_mono SimplicialComplex.restrict_le
  have hLX : L ⊆ X := faceLink_space_subset_restrict
  have hStX : coneSet v L ∩ X ⊆ L := hSt ▸ faceStar_inter_restrict_subset
  have hcov : T.space ⊆ coneSet v L ∪ X := hSt ▸ space_subset_faceStar_union
  have hXeq : EqOn h₁ h X :=
    SimplicialComplex.eqOn_of_simplexwise_affine
      (fun t ht => haff₁ t (SimplicialComplex.mem_restrict_faces.1 ht).1)
      (fun t ht => haff t (SimplicialComplex.mem_restrict_faces.1 ht).1) fun w hw => by
        obtain ⟨hwT, hwv⟩ := SimplicialComplex.mem_restrict_faces.1 hw
        exact hvert w hwT fun h' => hwv (by simp) h'
  have hpa := isPiecewiseAffineOn_of_faces hTf haff
  have hpa₁ := isPiecewiseAffineOn_of_faces hTf haff₁
  have hray : ∀ y ∈ L, ∀ t ∈ Icc (0 : ℝ) 1, h (t • y + (1 - t) • v) = t * h y :=
    fun y hy t ht => by rw [apply_combo_of_mem_faceLink haff hy ht, hv0]; ring
  have hray₁ : ∀ y ∈ L, ∀ t ∈ Icc (0 : ℝ) 1, h₁ (t • y + (1 - t) • v) = t * h y + (1 - t) :=
    fun y hy t ht => by
      rw [apply_combo_of_mem_faceLink haff₁ hy ht, hv1, hXeq (hLX hy)]; ring
  /- `U = {h ≥ 0} ∩ L` and its complement `V = {h ≤ 0} ∩ L` in the link sphere. -/
  obtain ⟨hUb₀, hUbd₀⟩ := hU.isPLBallE_and
  have hUeq : {x ∈ L | -h x ≤ 0} = {y ∈ L | 0 ≤ h y} := by
    ext x; simp only [mem_ofPred_eq, neg_nonpos]
  have hSeq : {x ∈ L | -h x = 0} = {y ∈ L | h y = 0} := by
    ext x; simp only [mem_ofPred_eq, neg_eq_zero]
  rw [hUeq] at hUb₀ hUbd₀
  rw [hSeq] at hUbd₀
  set U := {y ∈ L | 0 ≤ h y} with hUdef
  have hUL : U ⊆ L := fun y hy => hy.1
  obtain ⟨hVc, hVcb, hVcU⟩ := UKCollar.ballComplementStmt (m + 1) (Fin s → ℝ) L U hLk hUb₀ hUL
  have hcont : ContinuousOn h L := hpa.isPLOn.continuousOn.mono (hLX.trans hXT)
  have hVcl : IsClosed {y ∈ L | h y ≤ 0} :=
    hcont.preimage_isClosed_of_isClosed hLp.isCompact.isClosed isClosed_Iic
  have hVeq : closure (L \ U) = {y ∈ L | h y ≤ 0} := by
    refine subset_antisymm (closure_minimal (fun y hy => ⟨hy.1, ?_⟩) hVcl) fun y hy => ?_
    · exact (not_le.1 fun h0 => hy.2 ⟨hy.1, h0⟩).le
    · rcases hy.2.lt_or_eq with hlt | heq
      · exact subset_closure ⟨hy.1, fun hyU => (not_le.2 hlt) hyU.2⟩
      · have : y ∈ plBoundary (m + 1) U := by rw [hUbd₀]; exact ⟨hy.1, heq⟩
        rw [← hVcU] at this
        exact this.1
  rw [hVeq] at hVc hVcb
  rw [hUbd₀] at hVcb
  obtain ⟨hNp, Φ, hΦL, hΦ0⟩ := exists_plEquiv_coneExchange hLp notMem_space_faceLink
    isConeInjective_faceLink hLk hray hray₁ (hpa₁.isPLOn.mono hStT) hUb₀ hUbd₀ hVc hVcb
  /- Glue with the identity on the simplices without `v`. -/
  set X₂ := {x ∈ X | 0 ≤ h x} with hX₂def
  have hX₂Y : X₂ = {x ∈ X | 0 ≤ h₁ x} := by
    ext x
    constructor
    · rintro ⟨hx, h0⟩
      exact ⟨hx, by rw [hXeq hx]; exact h0⟩
    · rintro ⟨hx, h0⟩
      exact ⟨hx, by rw [← hXeq hx]; exact h0⟩
  have hg : ∀ t ∈ T.faces, ∃ g : (Fin s → ℝ) →ᵃ[ℝ] ℝ,
      EqOn (fun x => 1 - h x) g (convexHull ℝ (t : Set (Fin s → ℝ))) := fun t ht => by
    obtain ⟨g, hg⟩ := haff t ht
    exact ⟨AffineMap.const ℝ (Fin s → ℝ) (1 : ℝ) - g, fun x hx => by simp [hg hx]⟩
  have hX₂p : IsCompactPolyhedron X₂ := by
    have := isCompactPolyhedron_sublevel hXp ((isPiecewiseAffineOn_of_faces hTf hg).isPLOn.mono hXT)
      (fun y hy => by linarith [hle y (hXT hy)]) 1
    convert this using 1
    ext y
    simp only [mem_ofPred_eq, hX₂def]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  obtain ⟨Ψ, hΨ₁, hΨ₂⟩ := PLEquiv.exists_union hNp hX₂p Φ (plEquivOfEq hX₂Y)
    (fun x h₁' h₂' => (hΦL ⟨x, h₁'⟩ (hStX ⟨h₁'.1, h₂'.1⟩)).trans rfl)
    (fun y hy => by
      have hyL : y ∈ L := hStX ⟨hy.1.1, hy.2.1⟩
      have hy₁ : y ∈ {x ∈ coneSet v L | 0 ≤ h x} := ⟨hy.1.1, by rw [← hXeq hy.2.1]; exact hy.1.2⟩
      exact ⟨y, hy₁, hX₂Y ▸ hy.2, (hΦL ⟨y, hy₁⟩ hyL).symm⟩)
  have hNeq : {x ∈ coneSet v L | 0 ≤ h x} ∪ X₂ = {x ∈ T.space | -h x ≤ 0} := by
    ext x
    simp only [mem_union, mem_ofPred_eq, neg_nonpos, hX₂def]
    constructor
    · rintro (⟨hx, h0⟩ | ⟨hx, h0⟩)
      · exact ⟨hStT hx, h0⟩
      · exact ⟨hXT hx, h0⟩
    · rintro ⟨hx, h0⟩
      rcases hcov hx with h' | h'
      · exact Or.inl ⟨h', h0⟩
      · exact Or.inr ⟨h', h0⟩
  have hN₁eq : {x ∈ coneSet v L | 0 ≤ h₁ x} ∪ {x ∈ X | 0 ≤ h₁ x} =
      {x ∈ T.space | -h₁ x ≤ 0} := by
    ext x
    simp only [mem_union, mem_ofPred_eq, neg_nonpos]
    constructor
    · rintro (⟨hx, h0⟩ | ⟨hx, h0⟩)
      · exact ⟨hStT hx, h0⟩
      · exact ⟨hXT hx, h0⟩
    · rintro ⟨hx, h0⟩
      rcases hcov hx with h' | h'
      · exact Or.inl ⟨h', h0⟩
      · exact Or.inr ⟨h', h0⟩
  refine IsSublevelBall.of_plEquiv (Ψ.cast hNeq hN₁eq) (fun y => ?_) hN₁
  rw [PLEquiv.cast_apply]
  have hy : (y : Fin s → ℝ) ∈ {x ∈ coneSet v L | 0 ≤ h x} ∪ X₂ := by
    rw [hNeq]; exact y.2
  simp only [neg_lt_zero]
  rcases hy with hy | hy
  · change 0 < h y ↔ 0 < h₁ (Ψ.toHomeomorph ⟨y, Or.inl hy⟩ : Fin s → ℝ)
    rw [hΨ₁ y hy]
    have a := hy.2
    have b := (Φ.toHomeomorph ⟨y, hy⟩).2.2
    have c := hΦ0 ⟨y, hy⟩
    constructor
    · intro hp
      exact lt_of_le_of_ne b fun e => hp.ne' (c.2 e.symm)
    · intro hp
      exact lt_of_le_of_ne a fun e => hp.ne' (c.1 e.symm)
  · change 0 < h y ↔ 0 < h₁ (Ψ.toHomeomorph ⟨y, Or.inr hy⟩ : Fin s → ℝ)
    rw [hΨ₂ y hy, plEquivOfEq_apply, hXeq hy.1]

end Simplicial

end TopComb
