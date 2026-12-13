module

public import TopComb.Rips.CircleSample
public import TopComb.Rips.Critical.CriticalScale
public import TopComb.Rips.Critical.SimplexThreshold
public import TopComb.Index.Connectivity
public import TopComb.Index.JoinQuotient
public import TopComb.Index.JoinRealization

@[expose] public section

/-!
# Orthogonal circle samples and Vietoris–Rips complexes of odd spheres

`Sᵖ` and `S^q` sit in orthogonal coordinate blocks of `S^{p+q+1}`
(`TopComb.Rips.embedLeft`, `TopComb.Rips.embedRight`): the embeddings preserve angles, and points
of different blocks are at angle `π/2` (`TopComb.Rips.θ_embedLeft_embedRight`). For a scale
`π/2 ≤ r < π`, the Vietoris–Rips complex at scale `r` of the union of two finite antipodal samples
of the blocks contains the join of their Vietoris–Rips complexes, so its coindex is at least the
sum of their coindices plus one (`TopComb.Rips.exists_sample_coindexGE_join`, by
`TopComb.coindexGE_of_joinMap`).

Evenly spaced samples of the circle at a scale `2πl/(2l+1) < r < π` have coindex at least
`2l + 1` (`TopComb.Rips.exists_circleSample_coindexGE`, from
`TopComb.Rips.connectedBelow_vr_circleSample`). Placing `n` such samples in pairwise orthogonal
planes of `ℝ^{2n}` gives coindex at least `2kn + 2n − 1` on `S^{2n−1}` at every scale
`2πk/(2k+1) < r < π` with `r ≥ π/2` (`TopComb.Rips.exists_orthogonalSample_coindexGE`), hence the
bound `c_{2n−1, 2kn+2n−1} ≤ 2πk/(2k+1)` on the critical scale of arXiv:2301.00246
(`TopComb.Rips.cnk_sphere_odd_le`). This is the join construction in the proof of Theorem 2 of
arXiv:1907.06276 (H. Adams, J. Bush, F. Frick), with finite circle samples in place of the
homotopy types of `VR(S¹; r)` (Theorem 8 there, of M. Adamaszek and H. Adams).
-/

noncomputable section

open Real Set AbstractSimplicialComplex
open scoped RealInnerProductSpace

namespace TopComb.Rips

open Examples SphereJoin

section Embed

variable (p q : ℕ)

/-- The vector of the first block of `ℝ^{p+q+2} = ℝ^{p+1} ⊕ ℝ^{q+1}`. -/
def embedLeftVec (u : EuclideanSpace ℝ (Fin (p + 1))) : EuclideanSpace ℝ (Fin (p + q + 1 + 1)) :=
  (splitLp p q).symm (WithLp.toLp 2 (u, 0))

/-- The vector of the second block of `ℝ^{p+q+2} = ℝ^{p+1} ⊕ ℝ^{q+1}`. -/
def embedRightVec (u : EuclideanSpace ℝ (Fin (q + 1))) : EuclideanSpace ℝ (Fin (p + q + 1 + 1)) :=
  (splitLp p q).symm (WithLp.toLp 2 (0, u))

variable {p q}

theorem inner_embedLeftVec (u u' : EuclideanSpace ℝ (Fin (p + 1))) :
    ⟪embedLeftVec p q u, embedLeftVec p q u'⟫ = ⟪u, u'⟫ := by
  simp [embedLeftVec, LinearIsometryEquiv.inner_map_map]

theorem inner_embedRightVec (u u' : EuclideanSpace ℝ (Fin (q + 1))) :
    ⟪embedRightVec p q u, embedRightVec p q u'⟫ = ⟪u, u'⟫ := by
  simp [embedRightVec, LinearIsometryEquiv.inner_map_map]

theorem inner_embedLeftVec_embedRightVec (u : EuclideanSpace ℝ (Fin (p + 1)))
    (v : EuclideanSpace ℝ (Fin (q + 1))) : ⟪embedLeftVec p q u, embedRightVec p q v⟫ = 0 := by
  simp [embedLeftVec, embedRightVec, LinearIsometryEquiv.inner_map_map]

theorem norm_embedLeftVec (u : EuclideanSpace ℝ (Fin (p + 1))) :
    ‖embedLeftVec p q u‖ = ‖u‖ := by
  rw [norm_eq_sqrt_real_inner, inner_embedLeftVec, ← norm_eq_sqrt_real_inner]

theorem norm_embedRightVec (u : EuclideanSpace ℝ (Fin (q + 1))) :
    ‖embedRightVec p q u‖ = ‖u‖ := by
  rw [norm_eq_sqrt_real_inner, inner_embedRightVec, ← norm_eq_sqrt_real_inner]

variable (p q)

/-- `Sᵖ` as the unit sphere of the first block of `ℝ^{p+q+2}`. -/
def embedLeft (x : S p) : S (p + q + 1) :=
  ⟨embedLeftVec p q x.val, by simp [norm_embedLeftVec]⟩

/-- `S^q` as the unit sphere of the second block of `ℝ^{p+q+2}`. -/
def embedRight (y : S q) : S (p + q + 1) :=
  ⟨embedRightVec p q y.val, by simp [norm_embedRightVec]⟩

variable {p q}

theorem θ_embedLeft (x x' : S p) : θ (embedLeft p q x) (embedLeft p q x') = θ x x' := by
  rw [angle_formula, angle_formula]
  exact congrArg Real.arccos (inner_embedLeftVec _ _)

theorem θ_embedRight (y y' : S q) : θ (embedRight p q y) (embedRight p q y') = θ y y' := by
  rw [angle_formula, angle_formula]
  exact congrArg Real.arccos (inner_embedRightVec _ _)

theorem θ_embedLeft_embedRight (x : S p) (y : S q) :
    θ (embedLeft p q x) (embedRight p q y) = π / 2 := by
  rw [angle_formula]
  change Real.arccos ⟪embedLeftVec p q x.val, embedRightVec p q y.val⟫ = _
  rw [inner_embedLeftVec_embedRightVec, Real.arccos_zero]

theorem embedLeft_neg (x : S p) : embedLeft p q (-x) = -embedLeft p q x := by
  apply Subtype.ext
  change (splitLp p q).symm (WithLp.toLp 2 (-x.val, 0)) = -(splitLp p q).symm _
  rw [← map_neg]
  congr 1
  apply WithLp.ofLp_injective
  simp

theorem embedRight_neg (y : S q) : embedRight p q (-y) = -embedRight p q y := by
  apply Subtype.ext
  change (splitLp p q).symm (WithLp.toLp 2 (0, -y.val)) = -(splitLp p q).symm _
  rw [← map_neg]
  congr 1
  apply WithLp.ofLp_injective
  simp

end Embed

/-- The antipodal action on the Vietoris–Rips complex pushes barycentric coordinates forward
along the vertex involution. -/
theorem action_val {d : ℕ} {V : Type*} (M : Model d V) {r : ℝ} (hr : r < π) (h0 : 0 ≤ r)
    (x : Realization (vr M hr h0)) : (action M hr h0 x).1 = Finsupp.mapDomain M.s x.1 := by
  classical
  have h := PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val
    (FlagComplex.deck (refl M hr h0)) x
  convert h using 2 <;> rfl

theorem action_involutive' {d : ℕ} {V : Type*} (M : Model d V) {r : ℝ} (hr : r < π)
    (h0 : 0 ≤ r) : Function.Involutive (action M hr h0) := fun x => by
  apply Subtype.ext
  rw [action_val M hr h0 (action M hr h0 x), action_val M hr h0 x, ← Finsupp.mapDomain_comp,
    show (M.s ∘ M.s : V → V) = id from funext M.ss, Finsupp.mapDomain_id]

/-- Coindex of a Vietoris–Rips complex is monotone in the scale. -/
theorem coindexGE_mono_scale {d k : ℕ} {V : Type*} (M : Model d V) {r s : ℝ} (hr : r < π)
    (h0 : 0 ≤ r) (hs : s < π) (hrs : r ≤ s) (hc : CoindexGE (action M hr h0) k) :
    CoindexGE (action M hs (h0.trans hrs)) k :=
  flag_coindex_map (refl M hr h0) (refl M hs (h0.trans hrs)) id
    (fun _ _ h => le_trans h hrs) (fun _ => rfl) hc

private theorem mapDomain_sumMap_sumElim {α β : Type*} (s : Equiv.Perm α) (t : Equiv.Perm β)
    (hs : Function.Involutive s) (ht : Function.Involutive t) (f : α →₀ ℝ) (g : β →₀ ℝ) :
    Finsupp.mapDomain (Sum.map s t) (Finsupp.sumElim f g) =
      Finsupp.sumElim (Finsupp.mapDomain s f) (Finsupp.mapDomain t g) := by
  have hinj : Function.Injective (Sum.map s t) := Sum.map_injective.mpr ⟨s.injective, t.injective⟩
  ext (i | j)
  · rw [show (Sum.inl i : α ⊕ β) = Sum.map s t (Sum.inl (s i)) by simp [hs i],
      Finsupp.mapDomain_apply_of_injective hinj, Sum.map_inl, Finsupp.sumElim_inl,
      Finsupp.sumElim_inl, Finsupp.mapDomain_apply_of_injective s.injective]
  · rw [show (Sum.inr j : α ⊕ β) = Sum.map s t (Sum.inr (t j)) by simp [ht j],
      Finsupp.mapDomain_apply_of_injective hinj, Sum.map_inr, Finsupp.sumElim_inr,
      Finsupp.sumElim_inr, Finsupp.mapDomain_apply_of_injective t.injective]

/-- **Joins of orthogonal samples.** For finite antipodal samples `T₁ ⊆ Sᵖ`, `T₂ ⊆ S^q` and a
scale `π/2 ≤ r < π`, the union of `T₁` and `T₂` in orthogonal blocks of `S^{p+q+1}` has a
Vietoris–Rips complex of coindex at least `a + b + 1` if those of `T₁` and `T₂` have coindex at
least `a` and `b`: it contains the join of the two complexes, since points of different blocks are
at angle `π/2`. -/
theorem exists_sample_coindexGE_join {p q d : ℕ} (hd : p + q + 1 = d) {r : ℝ} (hr : r < π)
    (h0 : 0 ≤ r) (hπ2 : π / 2 ≤ r) {T₁ : Finset (S p)} (h₁ : ∀ x ∈ T₁, -x ∈ T₁)
    {T₂ : Finset (S q)} (h₂ : ∀ x ∈ T₂, -x ∈ T₂) {a b : ℕ}
    (hc₁ : CoindexGE (action (sample T₁ h₁) hr h0) a)
    (hc₂ : CoindexGE (action (sample T₂ h₂) hr h0) b) :
    ∃ (T : Finset (S d)) (hT : ∀ x ∈ T, -x ∈ T),
      CoindexGE (action (sample T hT) hr h0) (a + b + 1) := by
  classical
  subst hd
  let T : Finset (S (p + q + 1)) := T₁.image (embedLeft p q) ∪ T₂.image (embedRight p q)
  have hT : ∀ x ∈ T, -x ∈ T := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨-y, h₁ y hy, embedLeft_neg y⟩)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-y, h₂ y hy, embedRight_neg y⟩)
  refine ⟨T, hT, ?_⟩
  let M₁ := sample T₁ h₁
  let M₂ := sample T₂ h₂
  let M := sample T hT
  let K₁ := vr M₁ hr h0
  let K₂ := vr M₂ hr h0
  let K := vr M hr h0
  let φ : ↥T₁ ⊕ ↥T₂ → ↥T := Sum.elim
    (fun x => ⟨embedLeft p q x.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ x.2)⟩)
    (fun y => ⟨embedRight p q y.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ y.2)⟩)
  have hφθ : ∀ u v : ↥T₁ ⊕ ↥T₂, (∀ x y, u = Sum.inl x → v = Sum.inl y → θ x.1 y.1 ≤ r) →
      (∀ x y, u = Sum.inr x → v = Sum.inr y → θ x.1 y.1 ≤ r) → θ (φ u).1 (φ v).1 ≤ r := by
    rintro (x | x) (y | y) hl hr'
    · simpa [φ, θ_embedLeft] using hl x y rfl rfl
    · simpa [φ, θ_embedLeft_embedRight] using hπ2
    · simpa [φ, comm, θ_embedLeft_embedRight] using hπ2
    · simpa [φ, θ_embedRight] using hr' x y rfl rfl
  let Φ : PreAbstractSimplicialComplex.SimplicialMap (K₁.join K₂).toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex :=
    { toFun := φ
      map_face' := by
        intro σ hσ
        obtain ⟨hne, hL, hR⟩ := AbstractSimplicialComplex.mem_join_iff.mp hσ
        refine ⟨hne.image _, ?_⟩
        simp only [Finset.mem_image]
        rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
        refine hφθ u v ?_ ?_
        · rintro x y rfl rfl
          have hx : x ∈ σ.toLeft := Finset.mem_toLeft.mpr hu
          have hy : y ∈ σ.toLeft := Finset.mem_toLeft.mpr hv
          rcases hL with hL | hL
          · simp [hL] at hx
          · exact hL.2 x hx y hy
        · rintro x y rfl rfl
          have hx : x ∈ σ.toRight := Finset.mem_toRight.mpr hu
          have hy : y ∈ σ.toRight := Finset.mem_toRight.mpr hv
          rcases hR with hR | hR
          · simp [hR] at hx
          · exact hR.2 x hx y hy }
  have hodd : ∀ u, φ (Sum.map M₁.s M₂.s u) = M.s (φ u) := by
    rintro (x | y)
    · exact Subtype.ext (embedLeft_neg x.1)
    · exact Subtype.ext (embedRight_neg y.1)
  let qmap : C(Realization K₁ × Realization K₂ × Interval, Realization K) :=
    Φ.realizationMap.comp ⟨SimplicialJoin.point K₁ K₂, SimplicialJoin.continuous_point K₁ K₂⟩
  refine coindexGE_of_joinMap (τJ := action M hr h0) qmap ?_ ?_ ?_ hc₁ hc₂
  · rintro ⟨x, y, t⟩
    apply Subtype.ext
    change (Φ.realizationMap (SimplicialJoin.point K₁ K₂
        (action M₁ hr h0 x, action M₂ hr h0 y, t))).1 =
      (action M hr h0 (Φ.realizationMap (SimplicialJoin.point K₁ K₂ (x, y, t)))).1
    rw [action_val, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      ← Finsupp.mapDomain_comp]
    have hcomp : (M.s ∘ Φ : ↥T₁ ⊕ ↥T₂ → ↥T) = φ ∘ Sum.map M₁.s M₂.s :=
      funext fun u => (hodd u).symm
    rw [hcomp, Finsupp.mapDomain_comp]
    congr 1
    change Finsupp.sumElim ((1 - t.val) • (action M₁ hr h0 x).1)
        (t.val • (action M₂ hr h0 y).1) =
      Finsupp.mapDomain (Sum.map M₁.s M₂.s) (Finsupp.sumElim ((1 - t.val) • x.1) (t.val • y.1))
    rw [mapDomain_sumMap_sumElim _ _ M₁.ss M₂.ss, action_val, action_val,
      Finsupp.mapDomain_smul, Finsupp.mapDomain_smul]
  · intro x y y' t ht
    exact congrArg Φ.realizationMap (SimplicialJoin.point_zero K₁ K₂ x y y' t ht)
  · intro x x' y t ht
    exact congrArg Φ.realizationMap (SimplicialJoin.point_one K₁ K₂ x x' y t ht)

/-- **Circle samples.** For `2πl/(2l+1) < r < π` some evenly spaced antipodal sample of the circle
has a Vietoris–Rips complex at scale `r` of coindex at least `2l + 1`. -/
theorem exists_circleSample_coindexGE (l : ℕ) {r : ℝ} (hl : 2 * π * l / (2 * l + 1) < r)
    (hr : r < π) (h0 : 0 ≤ r) :
    ∃ (N : ℕ) (hN : Even N),
      CoindexGE (action (sample (circleSample N) (neg_mem_circleSample hN)) hr h0) (2 * l + 1) := by
  classical
  set c := 2 * π * l / (2 * (l : ℝ) + 1) with hc
  have hlpos : (0 : ℝ) < 2 * (l : ℝ) + 1 := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (max ((l : ℝ) + 2) (π / ((2 * (l : ℝ) + 1) * (r - c))))
  have hK₁ : (l : ℝ) + 2 < K := (le_max_left _ _).trans_lt hK
  have hK₂ := (le_max_right _ _).trans_lt hK
  have hKpos : (0 : ℝ) < K := by linarith
  have hrc : 0 < r - c := by linarith
  have hKN : l + 2 ≤ K := by exact_mod_cast hK₁.le
  have hN : Even (2 * (2 * l + 1) * K) := ⟨(2 * l + 1) * K, by ring⟩
  have : NeZero (2 * (2 * l + 1) * K) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have hNr : ((2 * (2 * l + 1) * K : ℕ) : ℝ) = 2 * (2 * (l : ℝ) + 1) * K := by push_cast; ring
  have hjr : ((2 * l * K + 1 : ℕ) : ℝ) = 2 * (l : ℝ) * K + 1 := by push_cast; ring
  set rK := 2 * π * ((2 * l * K + 1 : ℕ) : ℝ) / ((2 * (2 * l + 1) * K : ℕ) : ℝ) with hrK
  have hrK_eq : rK = c + π / ((2 * (l : ℝ) + 1) * K) := by
    rw [hrK, hNr, hjr, hc]
    field_simp
  have hD : (0 : ℝ) < 2 * (2 * (l : ℝ) + 1) * K := by positivity
  have h0K : 0 ≤ rK := by positivity
  have hrKle : rK ≤ r := by
    rw [hrK_eq]
    have : π / ((2 * (l : ℝ) + 1) * K) < r - c := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at hK₂
      linarith
    linarith
  have hrKπ : rK < π := hrKle.trans_lt hr
  have h₂ : rK < 2 * π * (((2 * l * K + 1 : ℕ) : ℝ) + 1) / ((2 * (2 * l + 1) * K : ℕ) : ℝ) := by
    rw [hrK, hNr]
    exact (div_lt_div_iff_of_pos_right hD).mpr (by nlinarith [pi_pos])
  have hcon := connectedBelow_vr_circleSample hN l (j := 2 * l * K + 1) (by nlinarith)
    (by nlinarith) hrKπ h0K le_rfl h₂
  refine ⟨2 * (2 * l + 1) * K, hN, ?_⟩
  exact coindexGE_mono_scale _ hrKπ h0K hr hrKle
    (ConnectedCover.coindex (action_involutive' _ hrKπ h0K) hcon)

/-- **Orthogonal circle samples.** For `2πk/(2k+1) < r < π` with `π/2 ≤ r`, some finite antipodal
sample of `S^{2n+1}` (a union of `n + 1` circle samples in pairwise orthogonal coordinate planes)
has a Vietoris–Rips complex at scale `r` of coindex at least `(2k+2)(n+1) − 1`. -/
theorem exists_orthogonalSample_coindexGE (k n : ℕ) {r : ℝ} (hk : 2 * π * k / (2 * k + 1) < r)
    (hr : r < π) (h0 : 0 ≤ r) (hπ2 : π / 2 ≤ r) :
    ∃ (T : Finset (S (2 * n + 1))) (hT : ∀ x ∈ T, -x ∈ T),
      CoindexGE (action (sample T hT) hr h0) (2 * k * n + 2 * k + 2 * n + 1) := by
  induction n with
  | zero =>
    obtain ⟨N, hN, hc⟩ := exists_circleSample_coindexGE k hk hr h0
    exact ⟨circleSample N, neg_mem_circleSample hN, by simpa using hc⟩
  | succ n ih =>
    obtain ⟨T, hT, hc⟩ := ih
    obtain ⟨N, hN, hc₁⟩ := exists_circleSample_coindexGE k hk hr h0
    obtain ⟨T', hT', hc'⟩ := exists_sample_coindexGE_join (p := 1) (q := 2 * n + 1)
      (d := 2 * (n + 1) + 1) (by ring) hr h0 hπ2 _ _ hc₁ hc
    exact ⟨T', hT', by convert hc' using 1; ring⟩

/-- **The critical scale of odd spheres.** `c_{2n+1, (2k+2)(n+1)−1} ≤ 2πk/(2k+1)` for the critical
scale of arXiv:2301.00246: odd maps from `S^{(2k+2)(n+1)−1}` into `VR(S^{2n+1}; r)` exist for
every `r > 2πk/(2k+1)`. -/
theorem cnk_sphere_odd_le' (k n : ℕ) :
    cnk (2 * n + 1) (2 * k * n + 2 * k + 2 * n + 1) ≤ 2 * π * k / (2 * k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [(cnk_eq_zero_iff _ _).mpr le_rfl]
  set c := 2 * π * k / (2 * (k : ℝ) + 1) with hc
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hcπ : c < π := by
    rw [hc, div_lt_iff₀ (by positivity)]
    nlinarith [pi_pos]
  have hcπ2 : π / 2 ≤ c := by
    rw [hc, le_div_iff₀ (by positivity)]
    nlinarith [pi_pos]
  by_contra! hlt
  set r := min ((c + cnk (2 * n + 1) (2 * k * n + 2 * k + 2 * n + 1)) / 2) ((c + π) / 2) with hr
  have hrπ : r < π := (min_le_right _ _).trans_lt (by linarith)
  have hcr : c < r := lt_min (by linarith) (by linarith)
  have h0 : 0 ≤ r := by linarith [hcπ2, pi_pos]
  obtain ⟨T, hT, hcoind⟩ := exists_orthogonalSample_coindexGE k n hcr hrπ h0 (by linarith)
  have hle : cnk (2 * n + 1) (2 * k * n + 2 * k + 2 * n + 1) ≤ r :=
    (criticalScale_mono_model (sample T hT) (whole (2 * n + 1)) Subtype.val (fun _ => rfl)
      (fun _ _ => le_rfl) _).trans (criticalScale_le_of_coindex h0 hrπ hcoind)
  have : r < cnk (2 * n + 1) (2 * k * n + 2 * k + 2 * n + 1) :=
    (min_le_left _ _).trans_lt (by linarith)
  linarith

/-- **The critical scale of odd spheres**, in the indexing of Theorem 2 of arXiv:1907.06276:
`c_{2n−1, 2kn+2n−1} ≤ 2πk/(2k+1)` for `n ≥ 1`. -/
theorem cnk_sphere_odd_le (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    cnk (2 * n - 1) (2 * k * n + 2 * n - 1) ≤ 2 * π * k / (2 * k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h₁ : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have h₂ : 2 * k * (m + 1) + 2 * (m + 1) - 1 = 2 * k * m + 2 * k + 2 * m + 1 := by
    rw [Nat.mul_add, Nat.mul_add]
    omega
  rw [h₁, h₂]
  exact cnk_sphere_odd_le' k m

end TopComb.Rips
