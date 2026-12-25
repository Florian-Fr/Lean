module

public import TopComb.LeraySchauder.RelatedFields
public import Mathlib.Algebra.BigOperators.Finprod
import TopComb.LeraySchauder.OrbitTypeZeros
import Mathlib.GroupTheory.CosetCover

/-!
# The winding numbers of related fields on the vectors fixed by one subgroup

A group `G` acts by linear isometries on the Euclidean spaces `V` and `W` and on an inner product
space `E` of arbitrary dimension. Let `H` be a subgroup with finite quotient `N(H) / H`, for example
a maximal torus of a compact Lie group, and let the vectors of `V` fixed by `H` have only finitely
many isotropy groups.

* `TopComb.LeraySchauder.RelatedFields.exists_rowWinding_sub_eq_finsum`: for two related fields
  from `V × E` to `W × E` the difference of the winding numbers on the vectors fixed by `H` is
  `∑ b K * [N(H) : N(H) ∩ K]`, where the sum is over isotropy groups `K ≥ H` of points of `Ω \ N`
  with `dim V^K = dim W^K`. It is assumed that `dim V^K ≤ dim W^K` for the isotropy groups `K ≥ H`
  of the points of `Ω \ N`;
* `TopComb.LeraySchauder.exists_isotropyGroup_fixedVec_eq`: near a point with isotropy group `K ≥ H`
  there are points with an isotropy group `J` such that `N(H) ∩ J = N(H) ∩ K` and such that `J` and
  `N(H) ∩ K` fix the same vectors of `V`.

The second statement transfers the condition on the dimensions, and the orbit types, from `G` to the
finite group `N(H) / H`, which acts on the vectors fixed by `H`.
-/

@[expose] public section

noncomputable section

open Set Metric Module Filter TauCeti TopComb.OrbitDegree
open scoped Topology

namespace TopComb.LeraySchauder

variable {G V W E : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {τ : G →* (V ≃ₗᵢ[ℝ] V)} {ρ : G →* (W ≃ₗᵢ[ℝ] W)} {σ : G →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup G}

theorem fixedVec_anti {M K : Subgroup G} (h : M ≤ K) : fixedVec τ K ≤ fixedVec τ M :=
  fun _ hx g hg => hx g (h hg)

/-- **Isotropy groups near a point.** Let the vectors of `V` fixed by `H` have only finitely many
isotropy groups, and let `K ≥ H` be the isotropy group of a point `p` of the open set `O` in
`V × E`. For every group `M` with `H ≤ M ≤ K` there is a point of `O` whose isotropy group `J` lies
between `M` and `K` and fixes the same vectors of `V` as `M`. -/
theorem exists_isotropyGroup_fixedVec_eq
    (hfin : {K | ∃ v ∈ fixedVec τ H, isotropyGroup τ v = K}.Finite) {O : Set (V × E)}
    (hO : IsOpen O) {p : V × E} (hp : p ∈ O) {M : Subgroup G} (hHM : H ≤ M)
    (hM : M ≤ isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2) :
    ∃ q ∈ O, M ≤ isotropyGroup τ q.1 ⊓ isotropyGroup σ q.2 ∧
      isotropyGroup τ q.1 ⊓ isotropyGroup σ q.2 ≤ isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2 ∧
      fixedVec τ (isotropyGroup τ q.1 ⊓ isotropyGroup σ q.2) = fixedVec τ M := by
  let 𝓙 : Set (Subgroup G) := {K | ∃ v ∈ fixedVec τ M, isotropyGroup τ v = K}
  have h𝓙 : 𝓙.Finite := hfin.subset fun K ⟨v, hv, hK⟩ => ⟨v, fixedVec_anti hHM hv, hK⟩
  have : Finite 𝓙 := h𝓙
  set K := isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2 with hK
  -- a vector `t` such that `K ∩ G_t` fixes the same vectors as `M`
  obtain ⟨⟨_, t, ht, rfl⟩, hJ⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ
    (p := fun K' : 𝓙 => (fixedVec τ (K ⊓ K'.1)).comap (fixedVec τ M).subtype) (by
      refine eq_univ_of_forall fun v => mem_iUnion.2 ⟨⟨_, v, v.2, rfl⟩, ?_⟩
      exact fun g hg => hg.2)
  have hJ' : fixedVec τ (K ⊓ isotropyGroup τ t) = fixedVec τ M :=
    le_antisymm (fixedVec_anti (le_inf hM fun g hg => ht g hg)) fun v hv =>
      (hJ.ge (Submodule.mem_top (x := (⟨v, hv⟩ : fixedVec τ M))) :)
  -- two points on the segment in direction `t` with the same isotropy group
  have hc : Continuous fun s : ℝ => (p.1 + s • t, p.2) := by fun_prop
  have hS : {s : ℝ | (p.1 + s • t, p.2) ∈ O}.Infinite := by
    refine infinite_of_mem_nhds (0 : ℝ) (hc.continuousAt.preimage_mem_nhds (hO.mem_nhds ?_))
    rwa [zero_smul, add_zero]
  have hpM : p.1 ∈ fixedVec τ M := fun g hg => (hM hg).1
  obtain ⟨s, hs, s', -, hne, he⟩ := hS.exists_ne_map_eq_of_mapsTo
    (f := fun s => isotropyGroup τ (p.1 + s • t)) (t := 𝓙)
    (fun s _ => ⟨_, (fixedVec τ M).add_mem hpM ((fixedVec τ M).smul_mem s ht), rfl⟩) h𝓙
  have key : isotropyGroup τ (p.1 + s • t) ⊓ isotropyGroup σ p.2 = K ⊓ isotropyGroup τ t := by
    ext g
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : τ g (p.1 + s' • t) = p.1 + s' • t := he.le h1
      replace h1 : τ g (p.1 + s • t) = p.1 + s • t := h1
      rw [map_add, map_smul] at h1 h3
      have h4 : (s - s') • τ g t = (s - s') • t := by
        have := congrArg₂ (· - ·) h1 h3
        simpa only [add_sub_add_left_eq_sub, ← sub_smul] using this
      have h5 : τ g t = t := smul_right_injective V (sub_ne_zero.2 hne) h4
      rw [h5] at h1
      exact ⟨⟨add_right_cancel h1, h2⟩, h5⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨?_, h2⟩
      change τ g (p.1 + s • t) = p.1 + s • t
      rw [map_add, map_smul, show τ g p.1 = p.1 from h1,
        show τ g t = t from h3]
  refine ⟨_, hs, ?_, ?_, ?_⟩ <;> dsimp only <;> rw [key]
  · exact le_inf hM fun g hg => ht g hg
  · exact inf_le_left
  · exact hJ'

section Weyl

variable (H) in
/-- The finite group `N(H) / H` for the vectors fixed by `H`. -/
private abbrev Q : Type _ :=
  Subgroup.normalizer (H : Set G) ⧸ H.subgroupOf (Subgroup.normalizer (H : Set G))

/-- The vectors of `V^H` fixed by a subgroup of `N(H) / H` are the vectors of `V` fixed by its
preimage. -/
private theorem finrank_fixedVec_weylRep {L : Subgroup (Q H)} {M : Subgroup G} (hHM : H ≤ M)
    (hMN : M ≤ Subgroup.normalizer (H : Set G))
    (hL : ∀ g : Subgroup.normalizer (H : Set G), QuotientGroup.mk g ∈ L ↔ (g : G) ∈ M) :
    finrank ℝ (fixedVec (weylRep τ H) L) = finrank ℝ (fixedVec τ M) := by
  let e : fixedVec (weylRep τ H) L ≃ₗ[ℝ] fixedVec τ M :=
    { toFun := fun x => ⟨((x : fixedVec τ H) : V), fun g hg =>
        congrArg Subtype.val (x.2 (QuotientGroup.mk ⟨g, hMN hg⟩) ((hL _).2 hg))⟩
      invFun := fun x => ⟨⟨x, fixedVec_anti hHM x.2⟩, fun q =>
        QuotientGroup.induction_on q fun g hg => Subtype.ext (x.2 g ((hL g).1 hg))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.finrank_eq

private theorem mk_mem_isotropyGroup (p : fixedVec τ H × fixedVec σ H)
    (g : Subgroup.normalizer (H : Set G)) :
    (QuotientGroup.mk g : Q H) ∈ isotropyGroup (weylRep τ H) p.1 ⊓ isotropyGroup (weylRep σ H) p.2 ↔
      (g : G) ∈ (isotropyGroup τ (p.1 : V) ⊓ isotropyGroup σ (p.2 : E)) ⊓
        Subgroup.normalizer (H : Set G) := by
  refine ⟨fun h => ⟨⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩, g.2⟩, fun h =>
    ⟨Subtype.ext h.1.1, Subtype.ext h.1.2⟩⟩

end Weyl

/-- **The difference of the winding numbers on the vectors fixed by `H`.** Let `N(H) / H` be finite,
and let the vectors of `V` fixed by `H` have finitely many isotropy groups. Consider two related
fields on `Ω`, homotopic on `N`, such that `dim V^K ≤ dim W^K` for the isotropy groups `K ≥ H` of
the points of `Ω \ N`. There are integers `b K`, zero except for finitely many isotropy groups
`K ≥ H` of points of `Ω \ N` with `dim V^K = dim W^K`, such that the difference of the winding
numbers is `∑ b K * [N(H) : N(H) ∩ K]`. The group `G` can be infinite. -/
theorem RelatedFields.exists_rowWinding_sub_eq_finsum {V W : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W] {τ : G →* (V ≃ₗᵢ[ℝ] V)} {ρ : G →* (W ≃ₗᵢ[ℝ] W)} {Ω N : Set (V × E)}
    {A A' : V × E → W × E} (h : RelatedFields τ ρ σ Ω N A A')
    (hH : H.relIndex (Subgroup.normalizer (H : Set G)) ≠ 0)
    (hfin : {K | ∃ v ∈ fixedVec τ H, isotropyGroup τ v = K}.Finite)
    (hd : ∀ p ∈ Ω, p ∉ N → H ≤ isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2 →
      finrank ℝ (fixedVec τ (isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2)) ≤
        finrank ℝ (fixedVec ρ (isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2)))
    (L : fixedVec τ H ≃L[ℝ] fixedVec ρ H) :
    ∃ b : Subgroup G → ℤ, b.support.Finite ∧
      (∀ K, b K ≠ 0 → K ∈ regionTypes τ ρ σ Ω N ∧ H ≤ K) ∧
      rowWinding σ L A Ω - rowWinding σ L A' Ω =
        ∑ᶠ K, b K * K.relIndex (Subgroup.normalizer (H : Set G)) := by
  classical
  let Z := Subgroup.normalizer (H : Set G)
  have : Finite (Q H) := Nat.finite_of_card_ne_zero hH
  have hF := h.fixed H
  -- the isotropy groups in `G` near a point of `Ω \ N` fixed by `H`
  have key (p : fixedVec τ H × fixedVec σ H) (hp : p ∈ fixedPart τ σ H Ω)
      (hpN : p ∉ fixedPart τ σ H N) : ∃ J : Subgroup G,
      (∃ q ∈ Ω, q ∉ N ∧ isotropyGroup τ q.1 ⊓ isotropyGroup σ q.2 = J) ∧ H ≤ J ∧
      J.relIndex Z = (isotropyGroup (weylRep τ H) p.1 ⊓ isotropyGroup (weylRep σ H) p.2).index ∧
      finrank ℝ (fixedVec (weylRep τ H)
        (isotropyGroup (weylRep τ H) p.1 ⊓ isotropyGroup (weylRep σ H) p.2)) =
          finrank ℝ (fixedVec τ J) ∧ finrank ℝ (fixedVec τ J) ≤ finrank ℝ (fixedVec ρ J) ∧
      finrank ℝ (fixedVec ρ J) ≤ finrank ℝ (fixedVec (weylRep ρ H)
        (isotropyGroup (weylRep τ H) p.1 ⊓ isotropyGroup (weylRep σ H) p.2)) := by
    set I := isotropyGroup τ (p.1 : V) ⊓ isotropyGroup σ (p.2 : E) with hI
    have hHI : H ≤ I := fun g hg => ⟨p.1.2 g hg, p.2.2 g hg⟩
    have hHM : H ≤ I ⊓ Z := le_inf hHI Subgroup.le_normalizer
    obtain ⟨q, ⟨hq, hqN⟩, h1, h2, h3⟩ := exists_isotropyGroup_fixedVec_eq (σ := σ) hfin
      (h.isOpen.sdiff h.isClosed) (p := ((p.1 : V), (p.2 : E))) ⟨hp, hpN⟩ hHM inf_le_left
    refine ⟨_, ⟨q, hq, hqN, rfl⟩, hHM.trans h1, ?_, ?_, hd q hq hqN (hHM.trans h1), ?_⟩
    · have h4 : (isotropyGroup τ q.1 ⊓ isotropyGroup σ q.2) ⊓ Z = I ⊓ Z :=
        le_antisymm (inf_le_inf_right _ h2) (le_inf h1 inf_le_right)
      rw [← Subgroup.inf_relIndex_right, h4, ← Subgroup.index_comap_of_surjective _
        (QuotientGroup.mk'_surjective (H.subgroupOf Z))]
      refine congrArg Subgroup.index (Subgroup.ext fun g => ?_)
      exact (mk_mem_isotropyGroup p g).symm
    · rw [h3]
      exact finrank_fixedVec_weylRep hHM inf_le_right (mk_mem_isotropyGroup p)
    · rw [finrank_fixedVec_weylRep hHM inf_le_right (mk_mem_isotropyGroup p)]
      exact Submodule.finrank_mono (fixedVec_anti h1)
  have hd' : ∀ p ∈ fixedPart τ σ H Ω, p ∉ fixedPart τ σ H N → finrank ℝ (fixedVec (weylRep τ H)
      (isotropyGroup (weylRep τ H) p.1 ⊓ isotropyGroup (weylRep σ H) p.2)) ≤
        finrank ℝ (fixedVec (weylRep ρ H)
          (isotropyGroup (weylRep τ H) p.1 ⊓ isotropyGroup (weylRep σ H) p.2)) := fun p hp hpN => by
    obtain ⟨J, -, -, -, h1, h2, h3⟩ := key p hp hpN
    exact h1.trans_le (h2.trans h3)
  let ι := regionTypes (weylRep τ H) (weylRep ρ H) (weylRep σ H) (fixedPart τ σ H Ω)
    (fixedPart τ σ H N)
  have := Fintype.ofFinite ι
  have hφ (i : ι) : ∃ J : Subgroup G, J ∈ regionTypes τ ρ σ Ω N ∧ H ≤ J ∧
      J.relIndex Z = i.1.index := by
    obtain ⟨_, p, hp, hpN, rfl, he⟩ := i
    obtain ⟨J, ⟨q, hq, hqN, hJ⟩, h0, h1, h2, h3, h4⟩ := key p hp hpN
    exact ⟨J, ⟨q, hq, hqN, hJ, h3.antisymm (h4.trans (he.symm.trans h2).le)⟩, h0, h1⟩
  choose φ hφ1 hφ2 hφ3 using hφ
  let D (i : ι) := (nonempty_isotropyModel_of_mem_regionTypes hF.isOpen hF.isClosed hd' i.2).some
  obtain ⟨b, hb⟩ := hF.exists_sub_eq_sum D hd' fun p hp hpN he =>
    ⟨⟨_, p, hp, hpN, rfl, he⟩, 1, (map_conj_one _).symm⟩
  have h1 := hb ⊥ (botEquiv (weylRep τ H) (weylRep ρ H) L)
  have e1 : rowWinding (weylRep σ H) (botEquiv (weylRep τ H) (weylRep ρ H) L)
      (fixedMap τ ρ σ H A) (fixedPart τ σ H Ω) = rowWinding σ L A Ω :=
    h.rowWinding_fixed (MonoidHom.id _) L
  have e2 : rowWinding (weylRep σ H) (botEquiv (weylRep τ H) (weylRep ρ H) L)
      (fixedMap τ ρ σ H A') (fixedPart τ σ H Ω) = rowWinding σ L A' Ω :=
    h.symm.rowWinding_fixed (MonoidHom.id _) L
  rw [e1, e2] at h1
  choose c hc using fun i : ι => (D i).dvd_orbitCoeff_bot (botEquiv (weylRep τ H) (weylRep ρ H) L)
  have hsupp : (fun K => ∑ i with φ i = K, b i * c i).support ⊆
      (Finset.univ.image φ : Finset _) := by
    intro K hK
    by_contra h2
    refine hK (Finset.sum_eq_zero fun i hi => (h2 ?_).elim)
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_univ i, (Finset.mem_filter.1 hi).2⟩)
  refine ⟨fun K => ∑ i with φ i = K, b i * c i, (Finset.finite_toSet _).subset hsupp,
    fun K hK => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 (hsupp hK))
    exact ⟨hφ1 i, hφ2 i⟩
  · rw [h1, finsum_eq_sum_of_support_subset _ (s := Finset.univ.image φ) fun K hK =>
      hsupp (left_ne_zero_of_mul hK)]
    rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := Finset.univ.image φ) fun i hi =>
      Finset.mem_image_of_mem φ hi]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hc i, ← (Finset.mem_filter.1 hi).2, hφ3 i]
    ring

end TopComb.LeraySchauder
