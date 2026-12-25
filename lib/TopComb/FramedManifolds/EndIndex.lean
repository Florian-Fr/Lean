module

public import TopComb.FramedManifolds.TopClass
public import TopComb.FramedManifolds.EndForm
public import TopComb.FramedManifolds.Isotropy
public import TopComb.FramedManifolds.NormalCharts
public import TopComb.FramedManifolds.Retraction

@[expose] public section

/-!
# The index of the end of a bordism

Let `h : X × ℝ → F ∪ {∞}` be a null-homotopy of the collapse map of finitely many framed embeddings
`eⱼ : M × F → X` that are isotopic to each other, where `M` is a closed connected oriented manifold
of dimension `2m`, `m` even. Then the index of `M` is `0`
(`TopComb.FramedManifolds.cupIndex_eq_zero_of_bordism`).

The fibre `Z` of a regular value of a smooth approximation of `h` is an oriented manifold whose part
over `t < -2` is a union of copies of `M × (-∞, -2)`. Duality for `Z` shows that a class of the end
that is orthogonal to the classes that extend over `Z` extends itself, and the transfers of the
framed embeddings show that the classes that extend are isotropic.
-/

noncomputable section

open Function Set Topology Module TauCeti TopologicalSpace

namespace TopComb.FramedManifolds

variable {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {M : Type} [TopologicalSpace M] [CompactSpace M] {ι : Type}
  {h : X × ℝ → OnePoint F} {e : ι → FramedEmbedding M F X} (B : Bordism h)

section End

/-- The part `t ≥ -2` of the bordism. -/
def Bordism.core {K : Set X} (hK : IsCompact K) {b : ℝ}
    (hh : ∀ p, h p ≠ OnePoint.infty → p.1 ∈ K ∧ p.2 ≤ b) : Compacts B.fibre where
  carrier := {z | -2 ≤ z.1.2}
  isCompact' := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    convert B.isCompact_fibre_inter hK hh (-2) using 1
    ext p
    exact ⟨fun ⟨z, hz, hp⟩ => hp ▸ ⟨z.2, hz⟩, fun hp => ⟨⟨p, hp.1⟩, hp.2, rfl⟩⟩

/-- **The end is a product**: the bordism is invariant under the translations of the points over
`t ≤ -1` that remain over `t ≤ -1`. -/
theorem Bordism.mem_fibre_congr (H : IsCollapseEnd h e) {x : X} {s t : ℝ} (hs : s ≤ -1)
    (ht : t ≤ -1) (hx : (x, s) ∈ B.fibre) : (x, t) ∈ B.fibre :=
  (H.mem_fibre_iff B ht).2 ((H.mem_fibre_iff B hs).1 hx)

/-- The homotopy `(x, t) ↦ (x, t + s c min(0, t + 1))`, `0 ≤ s ≤ 1`, that pushes the end down. -/
def Bordism.push (H : IsCollapseEnd h e) {c : ℝ} (hc : 0 ≤ c) :
    C(unitInterval × B.fibre, B.fibre) where
  toFun q := ⟨(q.2.1.1, q.2.1.2 + q.1 * c * min 0 (q.2.1.2 + 1)), by
    rcases le_total q.2.1.2 (-1) with ht | ht
    · refine B.mem_fibre_congr H ht ?_ q.2.2
      have h₁ : (q.1 : ℝ) * c * min 0 (q.2.1.2 + 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg q.1.2.1 hc) (min_le_left _ _)
      linarith
    · rw [min_eq_left (by linarith), mul_zero, add_zero]
      exact q.2.2⟩
  continuous_toFun := by fun_prop

/-- **The end can be pushed out of every compact set**: for a compact subset `K'` of the bordism
there is a homotopy of the bordism that starts at the identity, preserves the end `t < -2` and moves
the end out of `K'`. -/
theorem Bordism.exists_push (H : IsCollapseEnd h e) {K : Set X} (hK : IsCompact K) {b : ℝ}
    (hh : ∀ p, h p ≠ OnePoint.infty → p.1 ∈ K ∧ p.2 ≤ b) (K' : Set B.fibre) (hK' : IsCompact K') :
    ∃ (g : C(B.fibre, B.fibre)) (G : (ContinuousMap.id B.fibre).Homotopy g),
      (∀ t, ∀ x ∉ B.core hK hh, G (t, x) ∉ B.core hK hh) ∧ ∀ x ∉ B.core hK hh, g x ∉ K' := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ, ∀ z ∈ K', T ≤ z.1.2 := by
    obtain ⟨T, hT⟩ := (hK'.image (f := fun z : B.fibre => z.1.2) (by fun_prop)).bddBelow
    exact ⟨T, fun z hz => hT ⟨z, hz, rfl⟩⟩
  let c : ℝ := max 0 (-T)
  have hc : 0 ≤ c := le_max_left _ _
  have hle (t : unitInterval) (x : B.fibre) : (B.push H hc (t, x)).1.2 ≤ x.1.2 := by
    have h₁ : (t : ℝ) * c * min 0 (x.1.2 + 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg t.2.1 hc) (min_le_left _ _)
    change x.1.2 + t * c * min 0 (x.1.2 + 1) ≤ x.1.2
    linarith
  refine ⟨(B.push H hc).comp ⟨fun x => (1, x), by fun_prop⟩,
    { toContinuousMap := B.push H hc
      map_zero_left := fun x => Subtype.ext (Prod.ext rfl ?_)
      map_one_left := fun x => rfl }, fun t x hx hx' => ?_, fun x hx hx' => ?_⟩
  · change x.1.2 + (0 : ℝ) * c * min 0 (x.1.2 + 1) = x.1.2
    ring
  · have h₁ : (-2 : ℝ) ≤ (B.push H hc (t, x)).1.2 := hx'
    exact hx (show (-2 : ℝ) ≤ x.1.2 from h₁.trans (hle t x))
  · have h₁ : x.1.2 < -2 := not_le.1 hx
    have h₂ : T ≤ x.1.2 + (1 : ℝ) * c * min 0 (x.1.2 + 1) := hT _ hx'
    rw [min_eq_right (by linarith), one_mul] at h₂
    have h₃ : -T ≤ c := le_max_right _ _
    nlinarith

/-- The `j`-th copy of `M` in the end `t < -2` of the bordism, at `t = -3`. -/
def Bordism.copy (H : IsCollapseEnd h e) {K : Set X} (hK : IsCompact K) {b : ℝ}
    (hh : ∀ p, h p ≠ OnePoint.infty → p.1 ∈ K ∧ p.2 ≤ b) (j : ι) :
    C(M, ((B.core hK hh : Set B.fibre)ᶜ : Set B.fibre)) where
  toFun m := ⟨⟨(((e j).shift B.value).toMap (m, 0), -3),
    (H.mem_fibre_iff B (by norm_num)).2 (mem_iUnion.2 ⟨j, m, rfl⟩)⟩,
      not_le.2 (show (-3 : ℝ) < -2 by norm_num)⟩
  continuous_toFun := by fun_prop

/-- **The cohomology of the end** `t < -2` of the bordism is the product of the cohomologies of the
copies of `M`. -/
theorem Bordism.bijective_copiesPull [Finite ι] {k : Type} [CommRing k] (H : IsCollapseEnd h e)
    (hd : ∀ i j z w, (e i).toMap z = (e j).toMap w → i = j) {K : Set X} (hK : IsCompact K) {b : ℝ}
    (hh : ∀ p, h p ≠ OnePoint.infty → p.1 ∈ K ∧ p.2 ≤ b) (n : ℕ) :
    Function.Bijective (copiesPull (k := k) (B.copy H hK hh) n) := by
  let κ : (Σ _ : ι, M) → X := fun z => ((e z.1).shift B.value).toMap (z.2, 0)
  have hκc : Continuous κ := continuous_sigma fun j =>
    ((e j).shift B.value).toMap.continuous.comp (continuous_id.prodMk continuous_const)
  have hκi : Injective κ := by
    rintro ⟨i, x⟩ ⟨j, y⟩ hxy
    obtain rfl : i = j := hd i j _ _ hxy
    have := ((e i).shift B.value).isOpenEmbedding.injective hxy
    exact congrArg (Sigma.mk i) (Prod.ext_iff.1 this).1
  let κ' : (Σ _ : ι, M) ≃ₜ range κ := (hκc.isClosedEmbedding hκi).isEmbedding.toHomeomorph
  let U : Set B.fibre := ((B.core hK hh : Set B.fibre)ᶜ : Set B.fibre)
  have hU (u : U) : u.1.1.2 < -2 := not_le.1 u.2
  have hUκ (u : U) : u.1.1.1 ∈ range κ := by
    obtain ⟨j, m, hm⟩ := mem_iUnion.1 ((H.mem_fibre_iff B (by linarith [hU u])).1 u.1.2)
    exact ⟨⟨j, m⟩, hm⟩
  let g : C(U, Σ _ : ι, M) := ⟨fun u => κ'.symm ⟨u.1.1.1, hUκ u⟩, by fun_prop⟩
  have hg (u : U) : κ (g u) = u.1.1.1 := congrArg Subtype.val (κ'.apply_symm_apply ⟨_, hUκ u⟩)
  have hl (t : unitInterval) (u : U) : (1 - (t : ℝ)) * u.1.1.2 + t * (-3) < -2 := by
    have := hU u
    have h₀ := t.2.1
    have h₁ := t.2.2
    rcases eq_or_lt_of_le h₀ with h₂ | h₂
    · rw [← h₂]
      linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 this.le)]
  refine TopComb.FramedManifolds.bijective_copiesPull (B.copy H hK hh) g (fun j m => ?_)
    { toFun := fun q => ⟨⟨(q.2.1.1.1, (1 - (q.1 : ℝ)) * q.2.1.1.2 + q.1 * (-3)),
        B.mem_fibre_congr H (by linarith [hU q.2]) (by linarith [hl q.1 q.2]) q.2.1.2⟩,
          not_le.2 (hl q.1 q.2)⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun u => Subtype.ext (Subtype.ext (Prod.ext rfl (by simp)))
      map_one_left := fun u => Subtype.ext (Subtype.ext (Prod.ext (hg u).symm (by
        change (1 - (1 : ℝ)) * u.1.1.2 + 1 * (-3) = -3
        ring))) } n
  exact hκi (hg _)

end End

include B in
/-- **The end of a bordism has index zero.** Let `M` be a closed connected oriented manifold of
dimension `2m`, `m` even, and let `h : X × ℝ → F ∪ {∞}` be a null-homotopy with compact support, in
a bordism `B`, of the collapse map of finitely many disjoint framed embeddings `eⱼ = Tⱼ ∘ e₀` of `M`
in `X`, where the injective maps `Tⱼ : X → X` are homotopic to the identity by homotopies that move
only a bounded set into the image of `eⱼ`. Then `M` has index `0`. -/
theorem cupIndex_eq_zero_of_bordism [FiniteDimensional ℝ X] [FiniteDimensional ℝ F]
    [T2Space M] [ConnectedSpace M] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] {m d : ℕ} (o : HomologicalOrientation M E d)
    (hE : finrank ℝ E = d) [Fintype ι] [Nonempty ι] (hm : Even m) (hmd : m + m = d)
    (hX : d + finrank ℝ F = finrank ℝ X) (hF : 2 ≤ finrank ℝ F) (H : IsCollapseEnd h e)
    (hd : ∀ i j z w, (e i).toMap z = (e j).toMap w → i = j) {K : Set X} (hK : IsCompact K) {b : ℝ}
    (hh : ∀ p, h p ≠ OnePoint.infty → p.1 ∈ K ∧ p.2 ≤ b) (e₀ : FramedEmbedding M F X)
    (T : ι → C(X, X)) (hT : ∀ j z, (e j).toMap z = T j (e₀.toMap z)) (hTi : ∀ j, Injective (T j))
    (G : ∀ j, (ContinuousMap.id X).Homotopy (T j)) {R : ℝ}
    (hR : ∀ j t x, G j (t, x) ∈ range (e j).toMap → ‖x‖ ≤ R) (μ : AbsH ℝ M d →ₗ[ℝ] ℝ) :
    cupIndex hmd μ = 0 := by
  have hfin := finiteDimensional_absH ℝ M E m
  -- the ball `Q`
  obtain ⟨R', hR'⟩ := hK.isBounded.subset_closedBall (0 : X)
  let Q : Set X := Metric.closedBall 0 (max R R')
  have hQR (x : X) (hx : ‖x‖ ≤ R) : x ∈ Q :=
    mem_closedBall_zero_iff.2 (hx.trans (le_max_left _ _))
  have hQ (q : X × ℝ) (hq : q ∈ B.fibre) : q.1 ∈ Q :=
    Metric.closedBall_subset_closedBall (le_max_right _ _) (hR' (hh q hq.1).1)
  have hQj (j) : ((e j).shift B.value).core ⊆ Q := fun x hx =>
    hQ (x, -1) ((H.mem_fibre_iff B le_rfl).2 (mem_iUnion.2 ⟨j, hx⟩))
  have hQ₀ : (e₀.shift B.value).core ⊆ Q := by
    rintro _ ⟨x, rfl⟩
    refine hQR _ (hR (Classical.arbitrary ι) 1 _ ?_)
    rw [(G _).apply_one]
    exact ⟨_, hT _ _⟩
  -- the transfer, and a functional
  let Φ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
      PairH ℝ V {0}ᶜ (finrank ℝ V) ≃ₗ[ℝ] ℝ :=
    singularCohomologyComplSingletonFinrankEquivSelf (k := ℝ) (ModuleCat.of ℝ ℝ)
      (OpenPartialHomeomorph.refl V) (mem_univ 0)
  let u : PairH ℝ F {0}ᶜ (finrank ℝ F) := (Φ F).symm 1
  have hu : Submodule.span ℝ {u} = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v =>
      Submodule.mem_span_singleton.2 ⟨Φ F v, (Φ F).injective ?_⟩
    rw [map_smul, (Φ F).apply_symm_apply, smul_eq_mul, mul_one]
  let τ : AbsH ℝ M d →ₗ[ℝ] PairH ℝ X Qᶜ (finrank ℝ X) := (e₀.shift B.value).transfer u hX hQ₀
  have hτ (j) (x : AbsH ℝ M d) : ((e j).shift B.value).transfer u hX (hQj j) x = τ x := by
    refine (e₀.shift B.value).transfer_comp_eq ((e j).shift B.value) (T j) (fun z => hT j _)
      ?_ (G j) u hX hQ₀ (hQj j) (fun t x hx hx' => ?_) x
    · rintro x ⟨m, hm⟩
      exact ⟨m, hTi j ((hT j _).symm.trans hm)⟩
    · obtain ⟨m, hm⟩ := hx'
      exact hx (hQR x (hR j t x ⟨_, hm⟩))
  have h0Q : (0 : X) ∈ Q := by
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    have := hQ₀ ⟨x, rfl⟩
    exact Metric.mem_closedBall_self ((norm_nonneg _).trans (mem_closedBall_zero_iff.1 this))
  have hQs (y : X) (hy : y ∈ Q) : StarConvex ℝ y Q := (convex_closedBall _ _).starConvex hy
  let w : PairH ℝ X Qᶜ (finrank ℝ X) := pairPull (ContinuousMap.id X)
    (mapsTo_id_compl (singleton_subset_iff.2 h0Q)) (finrank ℝ X) ((Φ X).symm 1)
  have hw : w ≠ 0 := fun h₀ => by
    have h₁ := (bijective_pairPull_starConvex (k := ℝ) (hQs 0 h0Q) h0Q Metric.isBounded_closedBall
      (mapsTo_id_compl (singleton_subset_iff.2 h0Q)) (finrank ℝ X)).1 (h₀.trans (map_zero _).symm)
    exact one_ne_zero ((Φ X).symm.injective (h₁.trans (map_zero _).symm))
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Dual ℝ (PairH ℝ X Qᶜ (finrank ℝ X)), ξ w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hw ((Module.forall_dual_apply_eq_zero_iff ℝ w).1 hcon)
  have hφ : ξ ∘ₗ τ ≠ 0 := fun h₀ => by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
    obtain ⟨x, hx⟩ := (e₀.shift B.value).surjective_transfer hF hu hX hQ₀ ⟨x₀, rfl⟩
      (hQs _ (hQ₀ ⟨x₀, rfl⟩)) Metric.isBounded_closedBall w
    exact hξ (hx ▸ LinearMap.congr_fun h₀ x)
  -- the orientation of the bordism
  let W := EuclideanSpace ℝ (Fin (d + 1))
  have hW : finrank ℝ W = d + 1 := finrank_euclideanSpace_fin
  obtain ⟨cZ, ⟨oZ⟩⟩ := exists_orientation_fibre (G := W) (y := B.value) B.isOpen_support
    B.contDiffAt
    B.surjective (by omega) (by rw [hW, Module.finrank_prod, finrank_self]; omega)
  let _ : ChartedSpace W B.fibre := cZ
  let oZ' : HomologicalOrientation B.fibre W (finrank ℝ W) := oZ
  obtain ⟨z, hz⟩ := exists_endClass (k := ℝ) oZ' rfl (B.core hK hh)
    (B.exists_push H hK hh) (m := d) hW.symm
  -- classes of the bordism extend to a neighbourhood
  obtain ⟨E', hE', hZE, r, hEO, hr⟩ := exists_retraction (G := W) (Z := B.fibre)
    (O := {p | h p ≠ OnePoint.infty}) B.isClosed_fibre B.isOpen_support
    (fun q hq => hq.1)
  refine cupIndex_eq_zero_of_end hm hmd (B.copy H hK hh) (B.bijective_copiesPull H hd hK hh)
    (inclMap _) (evalInt z) (fun a ha => hz hmd a ha) (ξ ∘ₗ τ) (exists_eq_smul o hE hφ)
    (fun x => ?_) μ
  have h₁ := sum_transfer_eq_zero B H hd (t₁ := b + 1) (fun x => by
    by_contra hx
    linarith [(hh _ hx).2]) hE' hZE hEO u hX (absPull r d x) hQ hQj
  have h₂ (j) : absPull (endMap B H hZE j) d (absPull r d x) =
      absPull ((inclMap _).comp (B.copy H hK hh j)) d x := by
    rw [absPull_absPull]
    let y₀ (m : M) (t : ℝ) (ht : t ≤ -1) : B.fibre := ⟨(((e j).shift B.value).toMap (m, 0), t),
      (H.mem_fibre_iff B ht).2 (mem_iUnion.2 ⟨j, m, rfl⟩)⟩
    refine LinearMap.congr_fun (absPull_eq_of_homotopy (k := ℝ)
      { toFun := fun q => y₀ q.2 (-1 - 2 * q.1) (by linarith [q.1.2.1])
        continuous_toFun := by fun_prop
        map_zero_left := fun m => ?_
        map_one_left := fun m => Subtype.ext (Prod.ext rfl (by
          change -1 - 2 * (1 : ℝ) = -3
          norm_num)) } d) x
    have h₃ : y₀ m (-1 - 2 * (0 : ℝ)) (by norm_num) = y₀ m (-1) le_rfl :=
      Subtype.ext (Prod.ext rfl (by change -1 - 2 * (0 : ℝ) = -1; norm_num))
    exact h₃.trans (hr (y₀ m (-1) le_rfl)).symm
  refine Eq.trans ?_ ((congrArg ξ h₁).trans (map_zero ξ))
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hτ, h₂]
  rfl

end TopComb.FramedManifolds
