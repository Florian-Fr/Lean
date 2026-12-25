module

public import TopComb.Index.SubmanifoldThom.TubeCap
public import TopComb.Index.SubmanifoldThom.OrthogonalDisc

/-!
# Chapter 3, §3.2. The Thom class of a submanifold and the degree near a family of submanifolds

Lemma 3.2 is proved for a closed smooth oriented submanifold `N` of an oriented manifold `M`, a
compact subset of `N` and an arbitrary open set `W ⊆ M` containing the rest of `N`.

Lemma 3.5 treats a proper map `f : U → V` from an open subset of a manifold to a vector space and a
family of submanifolds `N_j` with subspaces `D_j`. By condition (c) the map `f` misses the nonzero
multiples of a vector outside `D_j` as soon as `dim N_j > dim D_j` for some `j`. The local degree of
a proper map is constant, so it vanishes at the origin in this case. The assertion of part b) is
proved without the assumption that such an index exists.
-/

@[expose] public section

noncomputable section

open Bundle CategoryTheory Module Set Metric Topology TauCeti TopComb TopComb.EquivHopf
  TopComb.SubmanifoldThom
open scoped Manifold ContDiff

namespace KushkuleyBalanov

section ThomClass

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {M N E F : Type} [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
  [SecondCountableTopology M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace (F × E) M]
  [IsManifold 𝓘(ℝ, E) ∞ N] [IsManifold 𝓘(ℝ, F × E) ∞ M]
  (f : SmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F × E) ∞ N M)
  (o : HomologicalOrientation N E (finrank ℝ E))
  (w : HomologicalOrientation M (F × E) (finrank ℝ (F × E)))

/-- **Lemma 3.2.** Let `N` be a closed smooth oriented submanifold of positive dimension and
positive codimension in the oriented manifold `M`. There is exactly one class of `(M, M ∖ N)` in
the degree of the codimension with value one on every positively oriented normal fibre, the Thom
class. For every compact set `X ⊆ N` and every open set `W ⊆ M` containing `N ∖ X`, its cap product
with the fundamental class of `M` along `X` is the image of the fundamental class of `N` along `X`
under the inclusion `(N, N ∖ X) → (M, W)`. The orientation of `M` is the product of the normal
orientation and the orientation of `N`, in this order. -/
theorem lemma_3_2_submanifold (hf : IsClosed (range f)) (hE : 0 < finrank ℝ E)
    (hF : 0 < finrank ℝ F) :
    ∃! t : (TopPair.ofSubset (X := TopCat.of M) (range (inclusion f))ᶜ).singularCohomology
        intCoeff ℤ intCoeff (finrank ℝ F),
      IsThomClass (inclusion f) o w t ∧
      ∀ (X : Set N) (hX : IsCompact X) (W : Set M) (hWo : IsOpen W)
        (hW : MapsTo (inclusion f) Xᶜ W),
        capOnSupport (isExcisiveTriad_of_isOpen intCoeff hf.isOpen_compl hWo)
            (compl_image_subset hW) Module.finrank_prod.symm t
            (w.fundamentalClassOn rfl (hX.image (inclusion f).continuous)) =
          TopPair.singularHomologyMap (sectionPairMap (inclusion f) hW) intCoeff (finrank ℝ E)
            (o.fundamentalClassOn rfl hX) := by
  obtain ⟨t, ht, hu⟩ := existsUnique_isThomClass f o w hf hE hF
  exact ⟨t, ⟨ht, fun X hX W hWo hW => ht.capOnSupport_fundamentalClassOn f hE hF hX hWo hW _⟩,
    fun t' ht' => hu t' ht'.1⟩

end ThomClass

section Family

variable {M G V : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [ChartedSpace G M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {s : ℕ} {E N : Fin (s + 1) → Type*}
  [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
  [∀ j, TopologicalSpace (N j)] [∀ j, ChartedSpace (E j) (N j)]
  (ι : ∀ j, SmoothEmbedding 𝓘(ℝ, E j) 𝓘(ℝ, G) ∞ (N j) M) (D : Fin (s + 1) → Submodule ℝ V)
  {U : TopologicalSpace.Opens M} (f : C(U, V))

/-- The union of the submanifolds whose dimension exceeds that of the corresponding subspace. -/
def excess : Set M := ⋃ j, ⋃ _ : finrank ℝ (D j) < finrank ℝ (E j), range (ι j)

/-- The hypotheses of Lemma 3.5 on a map `f : U → V`, submanifolds `N_j` and subspaces `D_j`,
where `N_0 = N` and `D_0 = D`. The requirement in (b) that the excess set is nonempty is stated
separately. -/
structure IsAdaptedFamily : Prop where
  /-- `N ∩ U` is connected. -/
  isPreconnected : IsPreconnected (range (ι 0) ∩ U)
  /-- The dimension of `D` is positive. -/
  finrank_pos : 0 < finrank ℝ (D 0)
  /-- (a) Each submanifold contains `N`. -/
  range_subset : ∀ j, range (ι 0) ⊆ range (ι j)
  /-- (a) Each subspace contains `D`. -/
  le : ∀ j, D 0 ≤ D j
  /-- (a) No submanifold is contained in `U`. -/
  not_subset : ∀ j, ¬ range (ι j) ⊆ U
  /-- (a) The map takes `N_j ∩ U` to `D_j`. -/
  mapsTo : ∀ j (x : U), (x : M) ∈ range (ι j) → f x ∈ D j
  /-- (b) The preimage of `D` lies in `N` and the excess set. -/
  preimage_subset : ∀ x : U, f x ∈ D 0 → (x : M) ∈ range (ι 0) ∪ excess ι D
  /-- (c) An excess subspace has an extension in which `f` takes no further values. -/
  exists_extension : ∀ j, finrank ℝ (D j) < finrank ℝ (E j) →
    ∃ P : Submodule ℝ V, D j < P ∧ ∀ x, f x ∈ P → f x ∈ D j
  /-- (d) The map is proper. -/
  isProperMap : IsProperMap f

variable {n : ℕ} (hG : finrank ℝ G = n) (hV : finrank ℝ V = n)
  (o : HomologicalOrientation U G n) (o' : HomologicalOrientation V V n)
  {ι D f}

include hV in
/-- The local degree at the origin of a proper map vanishes if the map takes values in a subspace
`P` only on a smaller subspace. -/
theorem localDegree_eq_zero_of_extension (hf : IsProperMap f)
    {D' P : Submodule ℝ V} (hP : D' < P) (h : ∀ x, f x ∈ P → f x ∈ D') :
    o.localDegree o' hG f 0 = 0 := by
  obtain ⟨v, hv, hvD⟩ := IsConcreteLE.exists_of_lt hP
  rw [(o.isLocallyConstant_localDegree o' hG hV hf).apply_eq_of_preconnectedSpace 0 v]
  exact o.localDegree_eq_zero_of_notMem_range o' hG hV f fun ⟨x, hx⟩ =>
    hvD (hx ▸ h x (hx.symm ▸ hv))

include hV

/-- Under the hypotheses of Lemma 3.5 the local degree at the origin vanishes whenever the excess
set of (b) is nonempty. -/
theorem localDegree_eq_zero_of_excess_nonempty (h : IsAdaptedFamily ι D f)
    (hne : (excess ι D).Nonempty) : o.localDegree o' hG f 0 = 0 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  obtain ⟨hd, -⟩ := mem_iUnion.mp hj
  obtain ⟨P, hP, hPf⟩ := h.exists_extension j hd
  exact localDegree_eq_zero_of_extension hG hV o o' h.isProperMap hP hPf

/-- **Lemma 3.5 a).** If the dimension of `N` is larger than that of `D`, the degree of `f` at the
origin is zero. -/
theorem lemma_3_5_a (h : IsAdaptedFamily ι D f) (hd : finrank ℝ (D 0) < finrank ℝ (E 0)) :
    o.localDegree o' hG f 0 = 0 := by
  obtain ⟨P, hP, hPf⟩ := h.exists_extension 0 hd
  exact localDegree_eq_zero_of_extension hG hV o o' h.isProperMap hP hPf

section Disc

variable [IsManifold 𝓘(ℝ, G) ∞ M] [FiniteDimensional ℝ (E 0)]
  [RiemannianBundle (fun y : M => TangentSpace 𝓘(ℝ, G) y)]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  (hP : finrank ℝ (E 0) + finrank ℝ P = finrank ℝ G)

include hP

/-- **Lemma 3.5 b)**, without the assumption that the excess set is nonempty. If the degree of `f`
at the origin is not zero, then `N` contains a zero of `f`. At each such zero there is a smoothly
embedded disc in `U`, orthogonal to `N` at its centre, whose boundary is mapped to the complement
of `D`. The disc can be chosen in any neighbourhood. An assumption on the dimensions of `N` and `D`
is not needed; by part a) the dimension of `N` is at most that of `D` here. -/
theorem lemma_3_5_b_general (h : IsAdaptedFamily ι D f) (hdeg : o.localDegree o' hG f 0 ≠ 0) :
    (∃ x : U, (x : M) ∈ range (ι 0) ∧ f x = 0) ∧
      ∀ (y : N 0) (hy : ι 0 y ∈ U), f ⟨ι 0 y, hy⟩ = 0 → ∀ Ω ∈ 𝓝 (ι 0 y),
        ∃ σ : P → M, IsDisc σ (ι 0 y) ((ι 0).tangentRange y (by simp))ᗮ ∧
          MapsTo σ (closedBall 0 1) (U ∩ Ω) ∧
          ∀ v ∈ sphere (0 : P) 1, ∀ hv : σ v ∈ U, f ⟨σ v, hv⟩ ∉ D 0 := by
  have hpre (x : U) (hx : f x ∈ D 0) : (x : M) ∈ range (ι 0) :=
    (h.preimage_subset x hx).resolve_right fun hE =>
      hdeg (localDegree_eq_zero_of_excess_nonempty hG hV o o' h ⟨_, hE⟩)
  constructor
  · by_contra hz
    refine hdeg (o.localDegree_eq_zero_of_notMem_range o' hG hV f ?_)
    rintro ⟨x, hx⟩
    exact hz ⟨x, hpre x (hx ▸ (D 0).zero_mem), hx⟩
  · intro y hy _ Ω hΩ
    obtain ⟨σ, hσ, hσΩ, hσN⟩ := exists_orthogonal_disc (P := P) (ι 0) y hP
      (Filter.inter_mem (U.isOpen.mem_nhds hy) hΩ)
    refine ⟨σ, hσ, hσΩ.mono_left (closedBall_subset_ball one_lt_two), fun v hv hvU hvD => ?_⟩
    have h1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
    have h0 := hσN v (mem_ball_zero_iff.mpr (h1.trans_lt one_lt_two)) (hpre _ hvD)
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1

/-- **Lemma 3.5 b).** If the dimensions of `N` and `D` agree and the degree of `f` at the origin is
not zero, then `N` contains a zero of `f`, and there is a disc in `U`, orthogonal to `N` and centred
at a zero of `f` in `N`, whose boundary is mapped to the complement of `D`. The nonempty excess set
is the first part of condition (b). By `localDegree_eq_zero_of_excess_nonempty` the degree is then
zero, and `lemma_3_5_b_general` is the statement without this condition. -/
theorem lemma_3_5_b (h : IsAdaptedFamily ι D f) (_hne : (excess ι D).Nonempty)
    (_hd : finrank ℝ (E 0) = finrank ℝ (D 0)) (hdeg : o.localDegree o' hG f 0 ≠ 0) :
    ∃ (y : N 0) (hy : ι 0 y ∈ U), f ⟨ι 0 y, hy⟩ = 0 ∧
      ∃ σ : P → M, IsDisc σ (ι 0 y) ((ι 0).tangentRange y (by simp))ᗮ ∧
        MapsTo σ (closedBall 0 1) U ∧
        ∀ v ∈ sphere (0 : P) 1, ∀ hv : σ v ∈ U, f ⟨σ v, hv⟩ ∉ D 0 := by
  obtain ⟨⟨⟨_, hxU⟩, ⟨y, rfl⟩, hx⟩, hdisc⟩ := lemma_3_5_b_general hG hV o o' hP h hdeg
  obtain ⟨σ, hσ, hσU, hσD⟩ := hdisc y hxU hx univ Filter.univ_mem
  exact ⟨y, hxU, hx, σ, hσ, hσU.mono_right inter_subset_left, hσD⟩

end Disc

end Family

end KushkuleyBalanov
