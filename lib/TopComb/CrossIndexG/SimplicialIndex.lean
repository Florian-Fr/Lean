module

public import TopComb.EquivariantComparison.FreePosetMap
public import TopComb.Index.GIndex

/-!
# The simplicial index, order complexes of `G`-posets and face posets

This file sets up the simplicial side of V. Bui, H. R. Daneshpajouh, R. Karasev, *The mapping index
through the lens of the cross-index*, arXiv:2605.12909, Section 2.1, for an arbitrary group `G`.

* **Order complexes.** For a poset `P` with an action of `G` by order automorphisms
  (`CovariantClass G P (· • ·) (· ≤ ·)`), the order complex `Δ P` (TauCeti's `orderComplex`) is a
  simplicial `G`-complex. If the action on `P` is free, so is the action on `‖Δ P‖`
  (`isFreeAction_realization_orderComplex`): a chain mapped to itself is fixed pointwise.
* **Face posets.** For a simplicial `G`-complex `K`, the face poset `F(K)`
  (`Face K.toPreAbstractSimplicialComplex`) is a `G`-poset; it is free if the action on `‖K‖` is
  free (`eq_one_of_smul_face_eq`). Since `Δ F(K)` is the barycentric subdivision of `K`,
  `ind ‖K‖ ≤ ind ‖Δ F(K)‖` (`gIndex_le_gIndex_orderComplex_face`).
* **The simplicial index** `sind K` (`sind G K`): the least `n` such that there is an equivariant
  simplicial map `K → E_n G = G^{*(n+1)}`, `⊤` if there is none and `⊥` for the empty complex
  (Definition 2.1 of the paper). A vertex map is simplicial to `E_n G` exactly when it sends the
  vertices of a face to pairwise distinct join factors, or to the same vertex (`MapsToE`).
  It is monotone under equivariant simplicial maps (`sind_le_of_simplicialMap`), and
  `ind ‖K‖ ≤ sind K` (`gIndex_le_sind`, inequality (2.2) of the paper).
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap TauCeti.SetLike

namespace TopComb.CrossIndexG

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  isSimplicialAction_orderComplex_of_covariant faceMulActionPre covariantClass_face

/-! ### Order complexes of `G`-posets -/

section OrderComplex

variable {G : Type*} [Group G] {P : Type*} [PartialOrder P] [MulAction G P]
  [CovariantClass G P (· • ·) (· ≤ ·)]

/-- A nonempty finite chain has a greatest element. -/
theorem exists_greatest_of_mem_orderComplex {c : Finset P} (hc : c ∈ orderComplex P) :
    ∃ m ∈ c, ∀ p ∈ c, p ≤ m := by
  classical
  rw [mem_orderComplex_iff] at hc
  obtain ⟨m, hm⟩ := c.exists_maximal hc.1
  refine ⟨m, hm.1, fun p hp => ?_⟩
  rcases hc.2.total (by exact_mod_cast hp) (by exact_mod_cast hm.1) with h | h
  · exact h
  · exact hm.2 hp h

/-- For a free action by order automorphisms, only the unit maps a chain to itself. -/
theorem eq_one_of_map_eq_of_isFree (hP : ∀ (g : G) (p : P), g • p = p → g = 1) (g : G)
    {c : Finset P} (hc : c ∈ orderComplex P) (h : c.map ⟨(g • ·), MulAction.injective g⟩ = c) :
    g = 1 := by
  obtain ⟨m, hm, hmax⟩ := exists_greatest_of_mem_orderComplex hc
  have hgm : g • m ∈ c := by
    rw [← h]
    exact Finset.mem_map_of_mem _ hm
  have hgm' : g⁻¹ • m ∈ c := by
    rw [← h] at hm
    obtain ⟨p, hp, hpm⟩ := Finset.mem_map.mp hm
    have : p = g⁻¹ • m := by
      rw [← hpm]
      simp
    exact this ▸ hp
  have h₁ : g • m ≤ m := hmax _ hgm
  have h₂ : m ≤ g • m := by
    have := smul_le_smul_of_covariant g (hmax _ hgm')
    rwa [smul_inv_smul] at this
  exact hP g m (le_antisymm h₁ h₂)

/-- **The order complex of a free `G`-poset is free**: if `G` acts freely on `P` by order
automorphisms, it acts freely on the realization `‖Δ P‖`. -/
theorem isFreeAction_realization_orderComplex (hP : ∀ (g : G) (p : P), g • p = p → g = 1) :
    IsFreeAction G (orderComplex P).Realization :=
  IsSimplicialAction.isFreeAction_realization_of_trivial_stabilizer (orderComplex P) G
    fun g _ hc h => eq_one_of_map_eq_of_isFree hP g hc h

omit [CovariantClass G P (· • ·) (· ≤ ·)] in
/-- An equivariant monotone map induces an equivariant simplicial map of order complexes. -/
theorem orderComplexMap_smul {Q : Type*} [PartialOrder Q] [MulAction G Q] [DecidableEq Q]
    (f : P →o Q) (hf : ∀ (g : G) (p : P), f (g • p) = g • f p) (g : G) (p : P) :
    orderComplexMap f (g • p) = g • orderComplexMap f p := by
  rw [orderComplexMap_apply, orderComplexMap_apply]
  exact hf g p

end OrderComplex

/-! ### Face posets of simplicial `G`-complexes -/

section Face

variable {G : Type*} [Group G] {V : Type*} {K : AbstractSimplicialComplex V} [MulAction G V]
  [K.IsSimplicialAction G]

/-- If `G` acts freely on `‖K‖`, only the unit fixes a face: the barycenter of a fixed face
would be a fixed point. -/
theorem eq_one_of_map_eq_of_isFreeAction (hK : IsFreeAction G K.Realization) (g : G)
    {σ : Finset V} (hσ : σ ∈ K) (h : σ.map ⟨(g • ·), MulAction.injective g⟩ = σ) : g = 1 := by
  let _ := K.faceMulAction G
  let F : Face K := ⟨σ, hσ⟩
  have hF : g • F = F := Subtype.ext (by rw [faceMulAction_smul_val]; exact h)
  let b : K.Realization := ⟨K.faceBarycenter F, K.faceBarycenter_mem_realization hσ⟩
  have hb : g • b = b := by
    apply Subtype.ext
    rw [realizationMulAction_smul_val]
    change Finsupp.mapDomain _ (K.faceBarycenter F) = K.faceBarycenter F
    rw [← faceBarycenter_smul, hF]
  exact hK hb

/-- **The face poset of a free complex is free**: if `G` acts freely on `‖K‖`, it acts freely on
the face poset `F(K)`. -/
theorem eq_one_of_smul_face_eq (hK : IsFreeAction G K.Realization) (g : G)
    (σ : Face K.toPreAbstractSimplicialComplex) (h : g • σ = σ) : g = 1 :=
  eq_one_of_map_eq_of_isFreeAction hK g σ.2 (congrArg Subtype.val h)

/-- An equivariant simplicial map induces an equivariant monotone map of face posets. -/
theorem faceOrderHom_smul {W : Type*} [DecidableEq W] {L : AbstractSimplicialComplex W}
    [MulAction G W] [L.IsSimplicialAction G]
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex)
    (hf : ∀ (g : G) (v : V), f (g • v) = g • f v) (g : G)
    (σ : Face K.toPreAbstractSimplicialComplex) :
    faceOrderHom f (g • σ) = g • faceOrderHom f σ := by
  apply Subtype.ext
  rw [coe_faceOrderHom_apply]
  show _ = (faceOrderHom f σ).1.map ⟨(g • ·), MulAction.injective g⟩
  rw [coe_faceOrderHom_apply]
  show (σ.1.map ⟨(g • ·), MulAction.injective g⟩).image f = _
  ext w
  simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨f v, ⟨v, hv, rfl⟩, (hf g v).symm⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨g • v, ⟨v, hv, rfl⟩, hf g v⟩

variable (K) in
/-- The `G`-homeomorphism `‖K‖ ≅ ‖sd K‖ = ‖Δ F(K)‖`, as a `G`-map. -/
def toOrderComplexFace : EquivariantMap G K.Realization
    (orderComplex (Face K.toPreAbstractSimplicialComplex)).Realization where
  toContinuousMap :=
    ⟨(barycentricSubdivisionRealizationHomeomorph K).symm,
      (barycentricSubdivisionRealizationHomeomorph K).symm.continuous⟩
  map_smul' := fun g x => barycentricSubdivisionRealizationHomeomorph_symm_smul K g x

variable (K) in
/-- `ind ‖K‖ ≤ ind ‖Δ F(K)‖`: the realization of the order complex of the face poset is the
barycentric subdivision of `‖K‖`. -/
theorem gIndex_le_gIndex_orderComplex_face {G : Type} [Group G] [MulAction G V]
    [K.IsSimplicialAction G] :
    GIndex.gIndex G K.Realization ≤
      GIndex.gIndex G (orderComplex (Face K.toPreAbstractSimplicialComplex)).Realization :=
  GIndex.gIndex_mono (toOrderComplexFace K)

end Face

/-! ### The simplicial index -/

section SimplicialIndex

variable {G : Type} [Group G] {V : Type*} [MulAction G V] (K : AbstractSimplicialComplex V)

variable (G) in
/-- `K` has an equivariant simplicial map to `E_n G = G^{*(n+1)}`: an equivariant map on the
vertices that sends two vertices of a face to the same vertex or to different join factors. -/
def MapsToE (n : ℕ) : Prop :=
  ∃ f : V → Σ _ : Fin (n + 1), G, (∀ (g : G) (v : V), f (g • v) = g • f v) ∧
    ∀ σ ∈ K, ∀ v ∈ σ, ∀ w ∈ σ, (f v).1 = (f w).1 → f v = f w

variable (G) in
open Classical in
/-- The **simplicial index** `sind K` (Definition 2.1 of arXiv:2605.12909): the least `n` such that
there is an equivariant simplicial map `K → E_n G`, `⊤` if there is none, and `⊥` (standing for
`-1`) for the empty complex. -/
def sind : WithBot ℕ∞ :=
  if IsEmpty V then ⊥ else if h : ∃ n, MapsToE G K n then (Nat.find h : WithBot ℕ∞) else ⊤

variable {K}

omit [Group G] [MulAction G V] in
/-- An equivariant vertex map to `E_n G` given by `MapsToE` is simplicial. -/
theorem MapsToE.image_mem [DecidableEq G] {n : ℕ} {f : V → Σ _ : Fin (n + 1), G}
    (hf : ∀ σ ∈ K, ∀ v ∈ σ, ∀ w ∈ σ, (f v).1 = (f w).1 → f v = f w) {σ : Finset V}
    (hσ : σ ∈ K) : σ.image f ∈ GIndex.E G n := by
  rw [TauCeti.mem_indexedJoin_iff]
  refine ⟨(K.isRelLowerSet_faces hσ).1.image f, fun a ha b hb hab => ?_⟩
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
  exact hf σ hσ v hv w hw hab

/-- An equivariant simplicial map `K → E_n G` gives `MapsToE`. -/
theorem mapsToE_of_simplicialMap [DecidableEq G] {n : ℕ}
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      (GIndex.E G n).toPreAbstractSimplicialComplex)
    (hf : ∀ (g : G) (v : V), f (g • v) = g • f v) : MapsToE G K n := by
  classical
  refine ⟨f, hf, fun σ hσ v hv w hw hvw => ?_⟩
  have h := f.map_face (σ := σ) hσ
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    TauCeti.mem_indexedJoin_iff] at h
  exact h.2 (Finset.mem_coe.mpr (Finset.mem_image_of_mem f hv))
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem f hw)) hvw

/-- The equivariant simplicial map `K → E_n G` of `MapsToE`. -/
theorem MapsToE.exists_simplicialMap [DecidableEq G] {n : ℕ} (h : MapsToE G K n) :
    ∃ f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      (GIndex.E G n).toPreAbstractSimplicialComplex, ∀ (g : G) (v : V), f (g • v) = g • f v := by
  obtain ⟨f, hf, hface⟩ := h
  exact ⟨⟨f, fun σ hσ => MapsToE.image_mem hface hσ⟩, hf⟩

/-- `MapsToE` for `E_m G` gives `MapsToE` for `E_n G`, `m ≤ n`. -/
theorem MapsToE.mono {m n : ℕ} (hmn : m ≤ n) (h : MapsToE G K m) : MapsToE G K n := by
  obtain ⟨f, hf, hface⟩ := h
  refine ⟨fun v => ⟨Fin.castLE (Nat.succ_le_succ hmn) (f v).1, (f v).2⟩, fun g v => ?_,
    fun σ hσ v hv w hw hvw => ?_⟩
  · dsimp only
    rw [hf g v]
    rfl
  · have h1 : (f v).1 = (f w).1 := Fin.castLE_injective (Nat.succ_le_succ hmn) hvw
    have h2 := hface σ hσ v hv w hw h1
    dsimp only
    rw [h2]

/-- An empty complex maps to every `E_n G`. -/
theorem mapsToE_of_isEmpty [IsEmpty V] (n : ℕ) : MapsToE G K n :=
  ⟨isEmptyElim, fun _ v => isEmptyElim v, fun _ _ v => isEmptyElim v⟩

theorem sind_eq_bot_iff : sind G K = ⊥ ↔ IsEmpty V := by
  classical
  unfold sind
  split_ifs with h₁ h₂ <;> simp [h₁]

/-- `sind K ≤ n` exactly when there is an equivariant simplicial map `K → E_n G`. -/
theorem sind_le_natCast_iff {n : ℕ} : sind G K ≤ n ↔ MapsToE G K n := by
  classical
  unfold sind
  split_ifs with h₁ h₂
  · exact ⟨fun _ => mapsToE_of_isEmpty n, fun _ => bot_le⟩
  · constructor
    · intro h
      have h' : Nat.find h₂ ≤ n := by exact_mod_cast h
      exact (Nat.find_spec h₂).mono h'
    · intro h
      exact_mod_cast Nat.find_min' h₂ h
  · constructor
    · intro h
      have h' : ((n : ℕ∞) : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := top_le_iff.mp h
      exact (ENat.natCast_ne_top n (WithBot.coe_injective h')).elim
    · intro h
      exact (h₂ ⟨n, h⟩).elim

/-- An equivariant simplicial map `K → E_n G` gives `sind K ≤ n`. -/
theorem sind_le_of_simplicialMap_E [DecidableEq G] {n : ℕ}
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      (GIndex.E G n).toPreAbstractSimplicialComplex)
    (hf : ∀ (g : G) (v : V), f (g • v) = g • f v) : sind G K ≤ n :=
  sind_le_natCast_iff.mpr (mapsToE_of_simplicialMap f hf)

/-- An element of `WithBot ℕ∞` is bounded by another one if all natural bounds pass and `⊥` is
only bounded by `⊥`. -/
theorem le_of_forall_natCast_le {a b : WithBot ℕ∞} (hbot : b = ⊥ → a = ⊥)
    (h : ∀ n : ℕ, b ≤ n → a ≤ n) : a ≤ b := by
  induction b using WithBot.recBotCoe with
  | bot => rw [hbot rfl]
  | coe b =>
    induction b using ENat.recTopCoe with
    | top => exact le_top
    | coe n => exact h n le_rfl

/-- **Monotonicity of the simplicial index** under equivariant simplicial maps. -/
theorem sind_le_of_simplicialMap {W : Type*} [DecidableEq W] [MulAction G W]
    {L : AbstractSimplicialComplex W}
    (φ : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex)
    (hφ : ∀ (g : G) (v : V), φ (g • v) = g • φ v) : sind G K ≤ sind G L := by
  refine le_of_forall_natCast_le (fun h => ?_) fun n hn => ?_
  · have : IsEmpty W := sind_eq_bot_iff.mp h
    exact sind_eq_bot_iff.mpr ⟨fun v => isEmptyElim (φ v)⟩
  · obtain ⟨f, hf, hface⟩ := sind_le_natCast_iff.mp hn
    refine sind_le_natCast_iff.mpr ⟨fun v => f (φ v), fun g v => by dsimp only; rw [hφ, hf], ?_⟩
    classical
    intro σ hσ v hv w hw hvw
    have h := φ.map_face (σ := σ) hσ
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex] at h
    exact hface _ h _ (Finset.mem_image_of_mem φ hv) _ (Finset.mem_image_of_mem φ hw) hvw

variable [K.IsSimplicialAction G]

/-- **Inequality (2.2)** of arXiv:2605.12909: `ind ‖K‖ ≤ sind K`, since an equivariant simplicial
map is continuous on realizations. -/
theorem gIndex_le_sind : GIndex.gIndex G K.Realization ≤ sind G K := by
  classical
  refine le_of_forall_natCast_le (fun h => ?_) fun n hn => ?_
  · have : IsEmpty V := sind_eq_bot_iff.mp h
    have : IsEmpty K.Realization := ⟨fun x => by
      obtain ⟨v, -⟩ := (K.isRelLowerSet_faces (K.support_mem x)).1
      exact isEmptyElim v⟩
    exact GIndex.gIndex_eq_bot_iff.mpr this
  · obtain ⟨f, hf⟩ := (sind_le_natCast_iff.mp hn).exists_simplicialMap
    exact GIndex.gIndex_le_of_map
      ⟨f.realizationMap, fun g x => SimplicialJoin.realizationMap_smul _ _ f hf g x⟩

end SimplicialIndex

end TopComb.CrossIndexG
