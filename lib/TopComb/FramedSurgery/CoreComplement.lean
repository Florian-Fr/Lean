module

public import TopComb.EquivariantHomotopy.StableTheory.DoubleCylinder
public import TopComb.KTheory.FixedPointRepresentationExamples.ConnectedSumConnectivity

@[expose] public section

/-!
# The complement of the core of a tube

Let `j : K × F → Z` be an open embedding, `F` a real inner product space of dimension `k + 1 ≥ 2`,
with closed core `j(K × 0)`.

* `TopComb.FramedSurgery.isPreconnected_compl_core`: if `Z` and `K` are connected and `Z` is locally
  connected, then `Z ∖ j(K × 0)` is connected;
* `TopComb.FramedSurgery.isNConnected_compl_core`: if `Z ∖ j(K × 0)` is path connected, then its
  inclusion in `Z` is `k`-connected.
-/

noncomputable section

open Set Topology Function Module TauCeti TopologicalSpace

open scoped unitInterval

namespace TopComb.FramedSurgery

/-- The product of the identity of `K` and a map with the disk lifting property in dimension `q`
has the disk lifting property in dimension `q`. -/
theorem hasDiskLifting_id_prodMap {K Y Z : Type} [TopologicalSpace K] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : C(Y, Z)} {q : ℕ} (hf : HasDiskLifting f q) :
    HasDiskLifting ((ContinuousMap.id K).prodMap f) q := by
  intro a b hab
  obtain ⟨a', ha', L, h₀, h₁, hL⟩ := hf (ContinuousMap.snd.comp a) (ContinuousMap.snd.comp b)
    fun x ↦ congrArg Prod.snd (hab x)
  have h1 : ∀ x : CubeDisk.boundary q, (b x).1 = (a x).1 := fun x ↦ congrArg Prod.fst (hab x)
  refine ⟨(ContinuousMap.fst.comp b).prodMk a', fun x ↦ Prod.ext (h1 x) (ha' x),
    ⟨fun p ↦ ((b p.2).1, L p), by fun_prop⟩, fun x ↦ Prod.ext rfl (h₀ x),
    fun x ↦ Prod.ext rfl (h₁ x), fun t x ↦ Prod.ext rfl (hL t x)⟩

variable {K F Z : Type} [TopologicalSpace K] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [TopologicalSpace Z] {j : K × F → Z}

/-- The core of a tube. -/
def tubeCore (j : K × F → Z) : Set Z := range fun x : K ↦ j (x, 0)

omit [TopologicalSpace K] [InnerProductSpace ℝ F] [TopologicalSpace Z] in
theorem apply_notMem_tubeCore (hj : Injective j) {p : K × F} : j p ∉ tubeCore j ↔ p.2 ≠ 0 := by
  refine not_congr ⟨?_, fun h ↦ ⟨p.1, congrArg j (Prod.ext rfl h.symm)⟩⟩
  rintro ⟨x, hx⟩
  exact (congrArg Prod.snd (hj hx)).symm

/-- **The complement of the core of a tube is connected** if the space and the core are connected
and the fibre has dimension at least 2. -/
theorem isPreconnected_compl_core [PreconnectedSpace Z] [PreconnectedSpace K] [Nonempty K]
    (hF : 1 < finrank ℝ F) (hj : IsOpenEmbedding j) (hc : IsClosed (tubeCore j)) :
    IsPreconnected (tubeCore j)ᶜ := by
  have hrank : 1 < Module.rank ℝ F := by
    have := FiniteDimensional.of_finrank_pos (K := ℝ) (V := F) (by omega)
    rw [← finrank_eq_rank]
    exact_mod_cast hF
  let T : Set Z := j '' (univ ×ˢ {0}ᶜ)
  have hT : IsPreconnected T := (isPreconnected_univ.prod
    (isConnected_compl_singleton_of_one_lt_rank hrank 0).isPreconnected).image _
      hj.continuous.continuousOn
  have hTs : T ⊆ (tubeCore j)ᶜ := by
    rintro _ ⟨p, hp, rfl⟩
    exact (apply_notMem_tubeCore hj.injective).2 hp.2
  have hTm : ∀ z ∈ range j, z ∉ tubeCore j → z ∈ T := by
    rintro _ ⟨p, rfl⟩ hp
    exact ⟨p, ⟨trivial, (apply_notMem_tubeCore hj.injective).1 hp⟩, rfl⟩
  have key : ∀ u v : Set Z, IsOpen u → IsOpen v → (tubeCore j)ᶜ ⊆ u ∪ v →
      (tubeCore j)ᶜ ∩ (u ∩ v) = ∅ → T ⊆ u → (tubeCore j)ᶜ ⊆ u := by
    intro u v hu hv huv h0 hTu z hz
    let U : Set Z := u ∩ (tubeCore j)ᶜ ∪ range j
    let V : Set Z := v ∩ (tubeCore j)ᶜ
    have h1 : (univ : Set Z) ⊆ U ∨ univ ⊆ V := by
      refine isPreconnected_iff_subset_of_disjoint.1 isPreconnected_univ U V
        ((hu.inter hc.isOpen_compl).union hj.isOpen_range) (hv.inter hc.isOpen_compl)
        (fun w _ ↦ ?_) ?_
      · by_cases hw : w ∈ tubeCore j
        · obtain ⟨x, hx⟩ := hw
          exact .inl (.inr ⟨_, hx⟩)
        · exact (huv hw).imp (fun h ↦ .inl ⟨h, hw⟩) fun h ↦ ⟨h, hw⟩
      · refine eq_empty_of_forall_notMem ?_
        rintro w ⟨-, hw, hwv, hws⟩
        have hwu : w ∈ u := hw.elim (fun h ↦ h.1) fun h ↦ hTu (hTm w h hws)
        exact (h0 ▸ ⟨hws, hwu, hwv⟩ : w ∈ (∅ : Set Z))
    rcases h1 with h1 | h1
    · exact (h1 trivial).elim (fun h ↦ h.1) fun h ↦ hTu (hTm z h hz)
    · obtain ⟨x⟩ := ‹Nonempty K›
      exact absurd ⟨x, rfl⟩ (h1 (mem_univ (j (x, 0)))).2
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv huv h0 ↦ ?_
  have h1 := isPreconnected_iff_subset_of_disjoint.1 hT u v hu hv (hTs.trans huv)
    (subset_empty_iff.1 fun z hz ↦ h0.le ⟨hTs hz.1, hz.2⟩)
  refine h1.imp (key u v hu hv huv h0) (key v u hv hu (union_comm u v ▸ huv) ?_)
  rw [inter_comm v u]
  exact h0

/-- **The connectivity of the inclusion of the complement of the core of a tube** `j : K × F → Z`,
`dim F = k + 1 ≥ 2`: it is `k`-connected if the complement is path connected. -/
theorem isNConnected_compl_core [Nonempty K] {k : ℕ} (hk : k ≠ 0) (hF : finrank ℝ F = k + 1)
    (hj : IsOpenEmbedding j) (hc : IsClosed (tubeCore j))
    (hp : IsPathConnected (tubeCore j)ᶜ) :
    (ContinuousMap.subtypeVal (tubeCore j)ᶜ).IsNConnected k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have : Nontrivial F := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨b, hb⟩ := exists_ne (0 : F)
  refine isNConnected_subtypeVal_of_cover hj.isOpen_range hc.isOpen_compl ?_ ?_ ?_
  · refine eq_univ_of_forall fun z ↦ ?_
    by_cases hz : z ∈ tubeCore j
    · obtain ⟨x, hx⟩ := hz
      exact .inl ⟨_, hx⟩
    · exact .inr hz
  · -- the pair is homeomorphic to `K × (F, F ∖ 0)`
    let i : C({v : F // v ≠ 0}, F) := ⟨Subtype.val, continuous_subtype_val⟩
    have h1 : i.IsNConnected (n + 1) := isNConnected_map_of_spaces
      (isNConnected_ne_zero (by omega)) (isNConnected_of_topologicalVectorSpace _ F) i
    have h2 : ((ContinuousMap.id K).prodMap i).IsNConnected (n + 1) :=
      isNConnected_of_hasDiskLifting fun q hq ↦ hasDiskLifting_id_prodMap (h1.hasDiskLifting hq)
    let e₁ : K × F ≃ₜ range j := hj.isEmbedding.toHomeomorph
    let e₂ : K × {v : F // v ≠ 0} ≃ₜ ((↑) ⁻¹' (tubeCore j)ᶜ : Set (range j)) :=
      { toFun := fun p ↦ ⟨e₁ (p.1, p.2), (apply_notMem_tubeCore hj.injective).2 p.2.2⟩
        invFun := fun z ↦ ((e₁.symm z.1).1, ⟨(e₁.symm z.1).2, (apply_notMem_tubeCore
          hj.injective).1 (by
            have h : j (e₁.symm z.1) = z.1 := congrArg Subtype.val (e₁.apply_symm_apply z.1)
            rw [h]
            exact z.2)⟩)
        left_inv := fun p ↦ by
          have h := e₁.symm_apply_apply (p.1, (p.2 : F))
          have h' : (e₁.symm (e₁ (p.1, (p.2 : F)))).1 = p.1 := congrArg Prod.fst h
          have h'' : (e₁.symm (e₁ (p.1, (p.2 : F)))).2 = p.2 := congrArg Prod.snd h
          exact Prod.ext h' (Subtype.ext h'')
        right_inv := fun z ↦ Subtype.ext (e₁.apply_symm_apply z.1)
        continuous_toFun := (e₁.continuous.comp (by fun_prop)).subtype_mk _
        continuous_invFun := by
          have h : Continuous fun z : ((↑) ⁻¹' (tubeCore j)ᶜ : Set (range j)) ↦ e₁.symm z.1 :=
            e₁.symm.continuous.comp continuous_subtype_val
          exact h.fst.prodMk (h.snd.subtype_mk _) }
    have h3 := ((e₁.toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected (n + 1)).comp h2).comp
      (e₂.symm.toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected (n + 1))
    convert h3 using 1
    exact ContinuousMap.ext fun z ↦ (congrArg Subtype.val (e₂.apply_symm_apply z)).symm
  · obtain ⟨x⟩ := ‹Nonempty K›
    have hx : j (x, b) ∈ (tubeCore j)ᶜ := (apply_notMem_tubeCore hj.injective).2 hb
    have := isPathConnected_iff_pathConnectedSpace.1 hp
    exact isNConnected_zero_of_joined fun z ↦
      ⟨⟨⟨j (x, b), hx⟩, ⟨_, rfl⟩⟩, PathConnectedSpace.joined _ _⟩

end TopComb.FramedSurgery
