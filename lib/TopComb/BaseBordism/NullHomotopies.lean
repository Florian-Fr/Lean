module

public import TopComb.BaseBordism.BoundaryForms
public import TopComb.BaseBordism.ComponentForms
public import TopComb.BaseBordism.Nonvanishing
public import TopComb.BaseBordism.SectionCharts
public import TopComb.BaseBordism.ThomSpaces
public import TopComb.BaseBordism.TransverseSections

@[expose] public section

/-!
# Zero sets of null-homotopic transverse maps to a Thom space

Let `P` be a bounded family of projections of rank `r` over a space `K`, with a class `Θ` of the
pair of the total space and the nonzero vectors that is nonzero on each fibre, and let
`c : X → Th(P)` be a map of a normed space `X` of dimension `4p + r` that is transverse to the zero
section and equal to `∞` outside a bounded set. The zero set `Y` of `c` is a closed orientable
manifold of dimension `4p` with a class `c^*Θ ∈ Hʳ(X, X ∖ Y; ℝ)`. If `c` is null-homotopic, by a
homotopy that is `∞` outside a bounded set, the form `(a, b) ↦ ξ((a ⌣ b)_!)` on `H²ᵖ(Y; ℝ)` has
index `0`, for the Gysin homomorphism of `c^*Θ` and each functional `ξ` on `H⁴ᵖ⁺ʳ(X, X ∖ Q; ℝ)`, `Q`
convex and bounded (`TopComb.BaseBordism.cupIndex_eq_zero_of_homotopy`).
-/

noncomputable section

open Set Function Topology TauCeti Module Filter
open TopComb.FramedManifolds
open scoped ContDiff unitInterval

namespace TopComb.BaseBordism

section Maps

variable {X K E : Type} [TopologicalSpace X] [TopologicalSpace K] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {P : C(K, E →L[ℝ] E)} (c : C(X, ThomSpace P)) {r : ℕ}

/-- The open set of the points with a value different from `∞`. -/
def finiteSet : Set X := {x | c x ≠ ThomSpace.infty}

/-- The zero set of a map to the Thom space. -/
def zeroSet : Set X := {x | c x ≠ ThomSpace.infty ∧ (c x).vec = 0}

theorem isOpen_finiteSet : IsOpen (finiteSet c) := ThomSpace.isOpen_ne_infty.preimage c.continuous

theorem zeroSet_subset : zeroSet c ⊆ finiteSet c := fun _ h => h.1

theorem isClosed_vec_le (R : ℝ) :
    IsClosed {x | c x ≠ ThomSpace.infty ∧ ‖(c x).vec‖ ≤ R} := by
  convert (ThomSpace.isClosed_norm_le (P := P) R).preimage c.continuous using 1
  ext x
  constructor
  · rintro ⟨h, h'⟩
    obtain ⟨z, hz⟩ := ThomSpace.exists_coe h
    refine ⟨z, ?_, hz⟩
    rwa [← hz] at h'
  · rintro ⟨z, hz, hx⟩
    exact ⟨fun h => ThomSpace.coe_ne_infty z (hx.trans h), by rw [← hx]; exact hz⟩

theorem isClosed_zeroSet : IsClosed (zeroSet c) := by
  convert isClosed_vec_le c 0 using 1
  ext x
  exact and_congr_right fun _ => norm_le_zero_iff.symm

/-- The restriction of a map to the Thom space to a map to the total space. -/
def finiteMap : C(finiteSet c, Tot P) :=
  ⟨fun x => (c x).toTot x.2, ThomSpace.continuous_toTot.comp
    (Continuous.subtype_mk (c.continuous.comp continuous_subtype_val) fun x => x.2)⟩

theorem coe_finiteMap (x : finiteSet c) : ThomSpace.coe (finiteMap c x) = c x :=
  ThomSpace.coe_toTot _ x.2

theorem mapsTo_finiteMap :
    MapsTo (finiteMap c) {x : finiteSet c | x.1 ∉ zeroSet c} {z : Tot P | z.vec ≠ 0} :=
  fun x hx h => hx ⟨x.2, (ThomSpace.vec_toTot _ x.2).symm.trans h⟩

/-- **The pull back** `c^*Θ ∈ Hʳ(X, X ∖ Y)` of a class of the total space and the nonzero vectors,
for the zero set `Y` of `c`. -/
def thomPull (Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} r) : PairH ℝ X (zeroSet c)ᶜ r :=
  (LinearEquiv.ofBijective _ (bijective_res (k := ℝ) (isClosed_zeroSet c) (isOpen_finiteSet c)
    (zeroSet_subset c) r)).symm (pairPull (finiteMap c) (mapsTo_finiteMap c) r Θ)

theorem res_thomPull (Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} r) :
    res (finiteSet c) r (thomPull c Θ) = pairPull (finiteMap c) (mapsTo_finiteMap c) r Θ :=
  (LinearEquiv.ofBijective _ (bijective_res (k := ℝ) (isClosed_zeroSet c) (isOpen_finiteSet c)
    (zeroSet_subset c) r)).apply_symm_apply _

end Maps

section Transverse

variable {X K E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {P : C(K, E →L[ℝ] E)} {r : ℕ}

/-- **Transverse maps to a Thom space**: the projection and the vector depend smoothly on the point
where the value is not `∞`, and the vector is a section transverse to zero. -/
structure IsTransverse (c : C(X, ThomSpace P)) : Prop where
  contDiffAt_proj : ∀ x ∈ finiteSet c, ContDiffAt ℝ ∞ (fun x => (c x).proj) x
  contDiffAt_vec : ∀ x ∈ finiteSet c, ContDiffAt ℝ ∞ (fun x => (c x).vec) x
  transverse : ∀ x ∈ zeroSet c, ∀ z, ∃ ξ, (c x).proj (fderiv ℝ (fun x => (c x).vec) x ξ) =
    (c x).proj z

/-- The base point of the values. -/
def baseMap (c : C(X, ThomSpace P)) : C(finiteSet c, K) :=
  ⟨fun x => (finiteMap c x).pt, Tot.continuous_pt.comp (finiteMap c).continuous⟩

omit [NormedSpace ℝ X] in
theorem apply_baseMap (c : C(X, ThomSpace P)) (x : finiteSet c) :
    P (baseMap c x) = (c x).proj := ThomSpace.proj_toTot _ x.2

theorem IsTransverse.isTransverseSection {c : C(X, ThomSpace P)} (hc : IsTransverse c)
    (hP : ∀ x, IsIdempotentElem (P x))
    (hr : ∀ x, finrank ℝ (LinearMap.range (P x : E →ₗ[ℝ] E)) = r) :
    IsTransverseSection P r (finiteSet c) (baseMap c) (fun x => (c x).proj) fun x => (c x).vec where
  isOpen := isOpen_finiteSet c
  idem_base := hP
  idem x hx := apply_baseMap c ⟨x, hx⟩ ▸ hP _
  contDiffAt_proj := hc.contDiffAt_proj
  contDiffAt := hc.contDiffAt_vec
  apply_eq x _ := (c x).proj_vec
  dist_lt x := by
    rw [apply_baseMap, dist_self]
    exact one_half_pos
  transverse x hx h := hc.transverse x ⟨hx, h⟩
  finrank_range x hx := apply_baseMap c ⟨x, hx⟩ ▸ hr _

theorem IsTransverse.mapsTo_toTot {c : C(X, ThomSpace P)} (hc : IsTransverse c)
    (hP : ∀ x, IsIdempotentElem (P x))
    (hr : ∀ x, finrank ℝ (LinearMap.range (P x : E →ₗ[ℝ] E)) = r) :
    MapsTo (hc.isTransverseSection hP hr).toTot {x : finiteSet c | x.1 ∉ zeroSet c}
      {z : Tot P | z.vec ≠ 0} := (hc.isTransverseSection hP hr).mapsTo_toTot

theorem IsTransverse.toTot_eq {c : C(X, ThomSpace P)} (hc : IsTransverse c)
    (hP : ∀ x, IsIdempotentElem (P x))
    (hr : ∀ x, finrank ℝ (LinearMap.range (P x : E →ₗ[ℝ] E)) = r) :
    finiteMap c = (hc.isTransverseSection hP hr).toTot := by
  refine ContinuousMap.ext fun x => Tot.ext rfl ?_
  change ((c x).toTot x.2).vec = P (baseMap c x) (c x).vec
  refine (ThomSpace.vec_toTot _ x.2).trans ?_
  rw [apply_baseMap, ThomSpace.proj_vec]

theorem IsTransverse.res_thomPull_eq {c : C(X, ThomSpace P)} (hc : IsTransverse c)
    (hP : ∀ x, IsIdempotentElem (P x))
    (hr : ∀ x, finrank ℝ (LinearMap.range (P x : E →ₗ[ℝ] E)) = r)
    (Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} r) :
    res (finiteSet c) r (thomPull c Θ) = pairPull (hc.isTransverseSection hP hr).toTot
      (hc.mapsTo_toTot hP hr) r Θ :=
  (res_thomPull c Θ).trans (DFunLike.congr_fun (pairPull_congr (hc.toTot_eq hP hr) _ _ r) Θ)

end Transverse

/-- The index of the zero functional is `0`. -/
theorem cupIndex_zero {X : Type} [TopologicalSpace X] {m d : ℕ} (h : m + m = d) :
    cupIndex h (0 : AbsH ℝ X d →ₗ[ℝ] ℝ) = 0 := by
  have h₁ := cupIndex_neg h (0 : AbsH ℝ X d →ₗ[ℝ] ℝ)
  rw [neg_zero] at h₁
  omega

section ZeroSet

variable {X K E F G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {P : C(K, E →L[ℝ] E)} {d n : ℕ} (hP : ∀ x, IsIdempotentElem (P x))
  (hr : ∀ x, finrank ℝ (LinearMap.range (P x : E →ₗ[ℝ] E)) = finrank ℝ F)
  {Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} (finrank ℝ F)} (hΘ : IsFibrewiseNonzero F Θ)
  {c : C(X, ThomSpace P)} (hc : IsTransverse c)

include hP hr hΘ hc in
/-- **The zero set** of a transverse map is an orientable manifold. -/
theorem IsTransverse.exists_orientation (hr₀ : 0 < finrank ℝ F)
    (hX : d + finrank ℝ F = finrank ℝ X) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) (zeroSet c),
      Nonempty (HomologicalOrientation (zeroSet c) (EuclideanSpace ℝ (Fin d)) d) := by
  have h := (hc.isTransverseSection hP hr).exists_orientation_zeros
    (G := EuclideanSpace ℝ (Fin d)) hΘ (A := zeroSet c) (fun _ => Iff.rfl)
    (hc.res_thomPull_eq hP hr Θ) rfl hr₀ (by rw [finrank_euclideanSpace_fin, hX])
  rwa [finrank_euclideanSpace_fin] at h

/-- **The functional of a transverse map**: `x ↦ ξ(x_!)` on `Hᵈ(Y; ℝ)`, for the zero set `Y` of `c`,
the Gysin homomorphism of the class `c^*Θ` and a functional `ξ` on `Hⁿ(X, X ∖ Q; ℝ)`, `Y ⊆ Q`. -/
def gysinEval (Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} (finrank ℝ F)) (c : C(X, ThomSpace P))
    {N : Set X} (hN : IsOpen N) (hYN : zeroSet c ⊆ N) (ρ : C(N, zeroSet c)) {Q : Set X}
    (hYQ : zeroSet c ⊆ Q) (hn : d + finrank ℝ F = n) (ξ : PairH ℝ X Qᶜ n →ₗ[ℝ] ℝ) :
    AbsH ℝ (zeroSet c) d →ₗ[ℝ] ℝ :=
  ξ ∘ₗ pairPull (ContinuousMap.id X) (mapsTo_id_compl hYQ) n ∘ₗ
    gysin (isClosed_zeroSet c) hN hYN ρ hn (thomPull c Θ)

include hP hr hΘ hc in
/-- The functional of a transverse map is not zero on each component of the zero set. -/
theorem IsTransverse.exists_gysinEval_ne_zero (hF : 2 ≤ finrank ℝ F) (hd : 2 ≤ d)
    (hX : finrank ℝ X = n) {N : Set X} (hN : IsOpen N) (hYN : zeroSet c ⊆ N)
    (ρ : C(N, zeroSet c)) (hρ : ∀ z, ρ (inclusionMap hYN z) = z) {Q : Set X} (hYQ : zeroSet c ⊆ Q)
    (hQ : Convex ℝ Q) (hQb : Bornology.IsBounded Q) (hn : d + finrank ℝ F = n)
    {ξ : PairH ℝ X Qᶜ n →ₗ[ℝ] ℝ} (hξ : ξ ≠ 0) (a : zeroSet c) :
    ∃ x, gysinEval Θ c hN hYN ρ hYQ hn ξ x ≠ 0 ∧
      ∀ (T : Type) [TopologicalSpace T] (f : C(T, zeroSet c)), (∀ t, f t ∉ connectedComponent a) →
        absPull f d x = 0 := by
  obtain ⟨u, -, hu, hu'⟩ := exists_generator F
  refine exists_gysin_ne_zero (G := EuclideanSpace ℝ (Fin d)) hu hd hF finrank_euclideanSpace_fin hX
    hn a (fun V hV => ?_) (isClosed_zeroSet c) hN hYN ρ hρ hYQ (hQ.starConvex (hYQ a.2)) hQb hξ
  obtain ⟨e, l, he, he₀, heV, -⟩ := (hc.isTransverseSection hP hr).exists_isThomChart
    (G := EuclideanSpace ℝ (Fin d)) hΘ (A := zeroSet c) (fun _ => Iff.rfl)
    (hc.res_thomPull_eq hP hr Θ) hu' rfl (by omega)
    (by rw [finrank_euclideanSpace_fin, hX, hn]) a hV
  exact ⟨e, _, he, he₀, fun z => (heV z).2⟩

end ZeroSet

section Bordism

variable {X K E F G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  {P : C(K, E →L[ℝ] E)} {r : ℕ}

/-- The zeros of a section over the finite set of a map to the Thom space are closed, if the vectors
at the zeros are bounded. -/
theorem isClosed_zeros_of_le {W K E : Type} [TopologicalSpace W] [TopologicalSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : C(K, E →L[ℝ] E)} (h : C(W, ThomSpace P))
    {S : W → E} (hS : Continuous fun p : finiteSet h => S p) {R : ℝ}
    (hR : ∀ p ∈ finiteSet h, S p = 0 → ‖(h p).vec‖ ≤ R) :
    IsClosed {p | p ∈ finiteSet h ∧ S p = 0} := by
  have h₃ : IsClosed {p : finiteSet h | S p = 0} := isClosed_eq hS continuous_const
  obtain ⟨A, hA, hAO⟩ := isClosed_induced_iff.1 h₃
  have hA' (p : finiteSet h) : p.1 ∈ A ↔ S p = 0 := Set.ext_iff.1 hAO p
  convert (isClosed_vec_le h R).inter hA using 1
  ext p
  exact ⟨fun hp => ⟨⟨hp.1, hR p hp.1 hp.2⟩, (hA' ⟨p, hp.1⟩).2 hp.2⟩,
    fun hp => ⟨hp.1.1, (hA' ⟨p, hp.1.1⟩).1 hp.2⟩⟩

omit [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
/-- The section of the bordism of a null-homotopy. -/
theorem exists_bordism_section (hP : ∀ x, IsIdempotentElem (P x)) {C : ℝ} (hC : ∀ x, ‖P x‖ ≤ C)
    (hr : ∀ x, finrank ℝ (LinearMap.range (P x : E →ₗ[ℝ] E)) = r)
    {c : C(X, ThomSpace P)} (hc : IsTransverse c) (H : C(I × X, ThomSpace P))
    (hH₀ : ∀ x, H (0, x) = c x) (hH₁ : ∀ x, H (1, x) = ThomSpace.infty) {Q : Set X}
    (hQ : Bornology.IsBounded Q) (hHQ : ∀ t, ∀ x ∉ Q, H (t, x) = ThomSpace.infty) :
    ∃ (h : C(X × ℝ, ThomSpace P)) (Q' : X × ℝ → E →L[ℝ] E) (S : X × ℝ → E)
      (T : IsTransverseSection P r (finiteSet h) (baseMap h) Q' S),
      HasCylinderEnd T.zeros (zeroSet c) ∧ (∀ p ∈ T.zeros, p.1 ∈ Q ∧ p.2 < 1) ∧
      (∀ x, h (x, -4) = c x) ∧ ∀ x ∈ finiteSet c, S (x, -4) = (c x).vec := by
  let h : C(X × ℝ, ThomSpace P) := ⟨fun p => H (projIcc 0 1 zero_le_one p.2, p.1),
    H.continuous.comp ((continuous_projIcc.comp continuous_snd).prodMk continuous_fst)⟩
  have h₀ (p : X × ℝ) (hp : p.2 ≤ 0) : h p = c p.1 := by
    change H (projIcc 0 1 zero_le_one p.2, p.1) = _
    rw [projIcc_of_le_left _ hp]
    exact hH₀ _
  have h₁ (p : X × ℝ) (hp : 1 ≤ p.2) : h p = ThomSpace.infty := by
    change H (projIcc 0 1 zero_le_one p.2, p.1) = _
    rw [projIcc_of_right_le _ hp]
    exact hH₁ _
  let O : Set (X × ℝ) := finiteSet h
  let q : X × ℝ → E →L[ℝ] E := fun p => (h p).proj
  let s : X × ℝ → E := fun p => (h p).vec
  have hO : IsOpen O := isOpen_finiteSet h
  have hq (p : O) : P (finiteMap h p).pt = q p := ThomSpace.proj_toTot _ p.2
  have hOt (p : X × ℝ) (hp : p ∈ O) (ht : p.2 ≤ 0) : p.1 ∈ finiteSet c := fun h₂ =>
    hp ((h₀ p ht).trans h₂)
  -- the maps are smooth and transverse over the negative numbers
  have hloc (p : X × ℝ) (ht : p.2 < 0) : (h : X × ℝ → ThomSpace P) =ᶠ[𝓝 p] c ∘ Prod.fst := by
    filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds ht] with p' hp'
    exact h₀ p' (le_of_lt hp')
  have hq' (p) (hp : p ∈ O) (ht : p.2 < 0) : ContDiffAt ℝ ∞ q p :=
    ((hc.contDiffAt_proj p.1 (hOt p hp ht.le)).comp p contDiffAt_fst).congr_of_eventuallyEq
      ((hloc p ht).fun_comp ThomSpace.proj)
  have hs₁ (p : X × ℝ) (ht : p.2 < 0) : s =ᶠ[𝓝 p] (fun x => (c x).vec) ∘ Prod.fst :=
    (hloc p ht).fun_comp ThomSpace.vec
  have hs' (p) (hp : p ∈ O) (ht : p.2 < 0) : ContDiffAt ℝ ∞ s p :=
    ((hc.contDiffAt_vec p.1 (hOt p hp ht.le)).comp p contDiffAt_fst).congr_of_eventuallyEq
      (hs₁ p ht)
  have hst (p) (hp : p ∈ O) (ht : p.2 < 0) (hsp : s p = 0) (z : E) :
      ∃ ξ, q p (fderiv ℝ s p ξ) = q p z := by
    have hc₀ : (c p.1).vec = 0 := by rw [← h₀ p ht.le]; exact hsp
    obtain ⟨ξ, hξ⟩ := hc.transverse p.1 ⟨hOt p hp ht.le, hc₀⟩ z
    refine ⟨(ξ, 0), ?_⟩
    have h₂ := ((hc.contDiffAt_vec p.1 (hOt p hp ht.le)).differentiableAt (by simp)).hasFDerivAt
    have h₃ : fderiv ℝ s p (ξ, 0) = fderiv ℝ (fun x => (c x).vec) p.1 ξ := by
      rw [(hs₁ p ht).fderiv_eq, (h₂.comp p hasFDerivAt_fst).fderiv]
      rfl
    change (h p).proj _ = (h p).proj z
    rw [h₃, h₀ p ht.le]
    exact hξ
  obtain ⟨Q', S, R, hQ'S, hQS, hQq, hSt, hSR, hend⟩ := exists_transverse_section (τ := Prod.snd) hO
    contDiff_snd (q := q) (s := s)
    (ThomSpace.continuousOn_proj.comp h.continuous.continuousOn fun p hp => hp)
    (ThomSpace.continuousOn_vec.comp h.continuous.continuousOn fun p hp => hp)
    (fun p hp => hq ⟨p, hp⟩ ▸ hP _) (fun p _ => (h p).proj_vec) (C := C)
    (fun p hp => hq ⟨p, hp⟩ ▸ hC _) hq' hs' hst
  have hdist (p : O) : dist (Q' p) (P (baseMap h p)) < 1 / 2 := by
    have := hQq p p.2
    rwa [← hq p] at this
  have hrank (p) (hp : p ∈ O) : finrank ℝ (LinearMap.range (Q' p : E →ₗ[ℝ] E)) = r := by
    have h₂ := hdist ⟨p, hp⟩
    refine le_antisymm ?_ ?_
    · rw [← hr (baseMap h ⟨p, hp⟩)]
      refine finrank_range_le_of_dist_lt_one ?_ (hQ'S p hp).1
      rw [dist_comm]
      linarith
    · rw [← hr (baseMap h ⟨p, hp⟩)]
      exact finrank_range_le_of_dist_lt_one (by linarith) (hP _)
  have T : IsTransverseSection P r O (baseMap h) Q' S :=
    ⟨hO, hP, fun p hp => (hQ'S p hp).1, fun p hp => (hQ'S p hp).2.1, fun p hp => (hQ'S p hp).2.2,
      hQS, hdist, hSt, hrank⟩
  let Z : Set (X × ℝ) := T.zeros
  have hZc : IsClosed Z := isClosed_zeros_of_le h T.continuous_section hSR
  have hZQ (p) (hp : p ∈ Z) : p.1 ∈ Q := by
    by_contra h₂
    exact hp.1 (hHQ _ _ h₂)
  have hZt (p) (hp : p ∈ Z) : p.2 < 1 := by
    by_contra h₂
    exact hp.1 (h₁ p (not_lt.1 h₂))
  have hcyl : HasCylinderEnd Z (zeroSet c) := by
    refine ⟨hZc, fun x t ht => ?_, fun a => ?_⟩
    · have h₂ : h (x, t) = c x := h₀ (x, t) (by linarith)
      constructor
      · rintro ⟨hO', hS'⟩
        refine ⟨fun h₃ => hO' (h₂.trans h₃), ?_⟩
        rw [← h₂]
        exact ((hend _ hO' ht).2).symm.trans hS'
      · rintro ⟨hc₁, hc₂⟩
        have hO' : (x, t) ∈ O := fun h₃ => hc₁ (h₂.symm.trans h₃)
        refine ⟨hO', ((hend _ hO' ht).2).trans ?_⟩
        change (h (x, t)).vec = 0
        rw [h₂, hc₂]
    · refine Metric.isCompact_of_isClosed_isBounded
        (hZc.inter (isClosed_le continuous_const continuous_snd)) ?_
      refine (hQ.prod (Metric.isBounded_Icc a 1)).subset fun p hp => ?_
      exact ⟨hZQ p hp.1, hp.2, (hZt p hp.1).le⟩
  have h₂ (x : X) : h (x, -4) = c x := h₀ (x, -4) (by norm_num)
  refine ⟨h, Q', S, T, hcyl, fun p hp => ⟨hZQ p hp, hZt p hp⟩, h₂, fun x hx => ?_⟩
  exact ((hend (x, -4) (fun h₃ => hx ((h₂ x).symm.trans h₃)) (by norm_num)).2).trans
    (congrArg ThomSpace.vec (h₂ x))

/-- **The bordism of a null-homotopy**: for a homotopy from the transverse map `c` to the constant
map `∞` that is `∞` over the points outside a bounded set `Q` there is a closed orientable manifold
`Z ⊆ X × ℝ` with the cylindrical end `Y × (-∞, -2]`, `Y` the zero set of `c`, with `Z ⊆ Q × ℝ`,
without points over `2`, and a class of `(X × ℝ, X × ℝ ∖ Z)` that extends `c^*Θ`. -/
theorem exists_bordism (hP : ∀ x, IsIdempotentElem (P x)) {C : ℝ} (hC : ∀ x, ‖P x‖ ≤ C)
    (hr : ∀ x, finrank ℝ (LinearMap.range (P x : E →ₗ[ℝ] E)) = r) (hr₀ : 0 < r)
    (hF : finrank ℝ F = r) {Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} r} (hΘ : IsFibrewiseNonzero F Θ)
    {c : C(X, ThomSpace P)} (hc : IsTransverse c) (H : C(I × X, ThomSpace P))
    (hH₀ : ∀ x, H (0, x) = c x) (hH₁ : ∀ x, H (1, x) = ThomSpace.infty) {Q : Set X}
    (hQ : Bornology.IsBounded Q) (hHQ : ∀ t, ∀ x ∉ Q, H (t, x) = ThomSpace.infty)
    (hG : finrank ℝ G + r = finrank ℝ (X × ℝ)) :
    ∃ (Z : Set (X × ℝ)) (U : PairH ℝ (X × ℝ) Zᶜ r), HasCylinderEnd Z (zeroSet c) ∧
      (∀ p ∈ Z, p.1 ∈ Q) ∧ (∀ x, (x, (2 : ℝ)) ∉ Z) ∧
      (∀ hs : MapsTo (slice X (-4)) (zeroSet c)ᶜ Zᶜ,
        pairPull (slice X (-4)) hs r U = thomPull c Θ) ∧
      ∃ _ : ChartedSpace G Z, Nonempty (HomologicalOrientation Z G (finrank ℝ G)) := by
  obtain ⟨h, Q', S, T, hcyl, hZ, hh, hS⟩ := exists_bordism_section hP hC hr hc H hH₀ hH₁ hQ hHQ
  have hO := isOpen_finiteSet h
  have hZO : T.zeros ⊆ finiteSet h := fun p hp => hp.1
  let e := LinearEquiv.ofBijective _ (bijective_res (k := ℝ) hcyl.isClosed hO hZO r)
  let U : PairH ℝ (X × ℝ) T.zerosᶜ r := e.symm (pairPull T.toTot T.mapsTo_toTot r Θ)
  have hU : res (finiteSet h) r U = pairPull T.toTot T.mapsTo_toTot r Θ := e.apply_symm_apply _
  refine ⟨T.zeros, U, hcyl, fun p hp => (hZ p hp).1,
    fun x hx => absurd (hZ _ hx).2 (by norm_num), fun hs => ?_,
    T.exists_orientation_zeros hΘ (fun _ => Iff.rfl) hU hF hr₀ hG⟩
  refine (bijective_res (k := ℝ) (isClosed_zeroSet c) (isOpen_finiteSet c) (zeroSet_subset c)
    r).1 ?_
  rw [res_thomPull]
  let j : C(finiteSet c, finiteSet h) := ⟨fun x => ⟨(x, -4), fun h₂ => x.2
    ((hh x).symm.trans h₂)⟩, by fun_prop⟩
  have hj : MapsTo j {x : finiteSet c | x.1 ∉ zeroSet c} {p : finiteSet h | p.1 ∉ T.zeros} :=
    fun x hx => hs hx
  have h₂ : res (finiteSet c) r (pairPull (slice X (-4)) hs r U) =
      pairPull j hj r (res (finiteSet h) r U) :=
    (pairPull_pairPull (inclMap _) (mapsTo_res _ _) (slice X (-4)) hs r U).trans
      (pairPull_pairPull j hj (inclMap _) (mapsTo_res _ _) r U).symm
  rw [h₂, hU, pairPull_pairPull]
  refine DFunLike.congr_fun (pairPull_congr (ContinuousMap.ext fun x => ?_) _ _ r) Θ
  have h₄ : finiteMap h (j x) = finiteMap c x := ThomSpace.coe_injective
    ((coe_finiteMap h (j x)).trans ((hh x).trans (coe_finiteMap c x).symm))
  have h₆ : (finiteMap h (j x)).pt = (finiteMap c x).pt := congrArg Tot.pt h₄
  refine Tot.ext h₆ ?_
  change P (finiteMap h (j x)).pt (S (x, -4)) = (finiteMap c x).vec
  have h₅ : S (x, -4) = (finiteMap c x).vec := (hS x x.2).trans (ThomSpace.vec_toTot _ x.2).symm
  rw [h₄, h₅, Tot.apply_vec]

/-- **Zero sets of null-homotopic maps have index `0`.** Let `c : X → Th(P)` be transverse to the
zero section, `dim X = d + r`, `d = 2m`, `m > 0` even, `r ≥ 2` the rank of `P`, and let `H` be a
homotopy from `c` to the constant map `∞` that is `∞` over the points outside a bounded convex set
`Q`. The form `x ↦ ξ((x ⌣ x)_!)` on `Hᵐ(Y; ℝ)`, `Y` the zero set of `c`, has index `0`. -/
theorem cupIndex_eq_zero_of_homotopy (hP : ∀ x, IsIdempotentElem (P x)) {C : ℝ}
    (hC : ∀ x, ‖P x‖ ≤ C)
    (hr : ∀ x, finrank ℝ (LinearMap.range (P x : E →ₗ[ℝ] E)) = finrank ℝ F) (hF : 2 ≤ finrank ℝ F)
    {Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} (finrank ℝ F)} (hΘ : IsFibrewiseNonzero F Θ)
    {c : C(X, ThomSpace P)} (hc : IsTransverse c) (H : C(I × X, ThomSpace P))
    (hH₀ : ∀ x, H (0, x) = c x) (hH₁ : ∀ x, H (1, x) = ThomSpace.infty) {Q : Set X}
    (hQ : Convex ℝ Q) (hQb : Bornology.IsBounded Q) (hHQ : ∀ t, ∀ x ∉ Q, H (t, x) = ThomSpace.infty)
    {m d n : ℕ} (hm : Even m) (hm₀ : 0 < m) (hmd : m + m = d) (hn : d + finrank ℝ F = n)
    (hX : finrank ℝ X = n) {N : Set X} (hN : IsOpen N) (hYN : zeroSet c ⊆ N)
    (ρ : C(N, zeroSet c)) (hρ : ∀ z, ρ (inclusionMap hYN z) = z) (hYQ : zeroSet c ⊆ Q)
    (ξ : PairH ℝ X Qᶜ n →ₗ[ℝ] ℝ) : cupIndex hmd (gysinEval Θ c hN hYN ρ hYQ hn ξ) = 0 := by
  by_cases hξ : ξ = 0
  · rw [gysinEval, hξ, LinearMap.zero_comp, cupIndex_zero]
  obtain ⟨_, ⟨o⟩⟩ := hc.exists_orientation hP hr hΘ (d := d) (by omega) (hn.trans hX.symm)
  obtain ⟨Z, U, hcyl, hZQ, hZ₂, hU, _, ⟨oZ⟩⟩ := exists_bordism (G := EuclideanSpace ℝ (Fin (d + 1)))
    hP hC hr (by omega) rfl hΘ hc H hH₀ hH₁ hQb hHQ (by
      rw [finrank_euclideanSpace_fin, finrank_prod, finrank_self, hX]
      omega)
  have : CompactSpace (zeroSet c) := isCompact_iff_compactSpace.1 hcyl.isCompact_end
  have := finiteDimensional_absH ℝ (zeroSet c) (EuclideanSpace ℝ (Fin d)) m
  refine cupIndex_gysin_eq_zero hcyl oZ finrank_euclideanSpace_fin.symm hmd hZ₂ hZQ hYQ hn U ξ
    (isClosed_zeroSet c) hN hYN ρ hρ (fun x => ?_) ?_
  · rw [hU]
    rfl
  · exact cohomologyCup_eq_zero_of_mem_radical o finrank_euclideanSpace_fin hm hmd
      (hc.exists_gysinEval_ne_zero hP hr hΘ hF (by omega) hX hN hYN ρ hρ hYQ hQ hQb hn hξ)

end Bordism

end TopComb.BaseBordism
