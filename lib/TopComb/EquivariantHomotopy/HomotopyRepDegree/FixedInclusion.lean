module

public import TauCeti.Topology.CWComplex.Classical.Zero
public import TopComb.EquivariantHomotopy.HomotopyRep.OrientationBehaviour
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.CellExtension
public import TopComb.Homotopy.Sphere
public import TopComb.Homotopy.SphereFactor
public import TopComb.Nerve.TwoOutOfThree

/-!
# Fixed sets of equal dimension

Let `X` be a homotopy representation of a finite group `G`, with `X^H` a homotopy
`(d(H) - 1)`-sphere of dimension `d(H) - 1` for all subgroups `H`. Tom Dieck, *Transformation
Groups*, II(10.12)–(10.14), pp. 171–172 (due to Laitinen):

* `Geometric.exists_homotopyEquiv_inclusion`: `X^K ⊆ X^H` is a homotopy equivalence for `H ≤ K`
  with `d(H) = d(K)`;
* `Geometric.dim_sup`: if `H ≤ K, L` and `d(K) = d(L) = d(H)`, then `d(⟨K, L⟩) = d(H)`;
* `Geometric.isGreatest_dimHull`: there is a largest group `Ĥ ≥ H` with `d(Ĥ) = d(H)`;
* `Geometric.exists_stabilizer_eq_dimHull`: `Ĥ` is an isotropy group if `X^H` is not empty.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti unitInterval Metric
open ContinuousMap (HomotopyEquiv)
open TopComb.RelGCWComplex (isotropyIn)

namespace TopComb.HomotopyRep

open HomotopySphere

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

/-- The inclusion `X^K ⊆ X^H` for `H ≤ K`. -/
def fixedInclusion (X : Type) [TopologicalSpace X] [MulAction G X] {H K : Subgroup G}
    (h : H ≤ K) : C(fixedPoints K X, fixedPoints H X) where
  toFun x := ⟨x, fun g => x.2 ⟨g, h g.2⟩⟩
  continuous_toFun := by fun_prop

/-- The inclusion of fixed sets is the identity on points. -/
@[simp] theorem coe_fixedInclusion {H K : Subgroup G} (h : H ≤ K) (x : fixedPoints K X) :
    (fixedInclusion X h x : X) = x := rfl

/-- The sphere `S^m` is `(m - 1)`-connected. -/
theorem subsingleton_homotopyGroup_model (m : ℕ) : ∀ k < m, ∀ y : Model (m + 1),
    Subsingleton (HomotopyGroup (Fin k) (Model (m + 1)) y) := fun k hk y =>
  subsingleton_homotopyGroup_sphere_of_lt (n := m) finrank_euclideanSpace_fin (by simpa using hk) y

/-- A constant map between homotopy spheres which are not empty is not a homotopy equivalence. -/
theorem _root_.TopComb.HomotopySphere.HasIndex.not_homotopyEquiv_const {S T : Type}
    [TopologicalSpace S] [TopologicalSpace T]
    {n : ℕ} (hS : HasIndex S (n + 1)) (e : HomotopyEquiv T S) {c : S} (he : ∀ x, e x = c) :
    False := by
  have hc : ContractibleSpace S := by
    rw [contractible_iff_id_nullhomotopic]
    refine ⟨c, e.right_inv.symm.trans (homotopic_of_eq fun x => he _)⟩
  have hc' : ContractibleSpace (Model (n + 1)) := hS.some.symm.contractibleSpace
  have h (k : ℕ) : TopologicalSpace.IsNConnected k (Model (n + 1)) :=
    (TopologicalSpace.isNConnected_def k _).mpr ⟨inferInstance, fun _ _ _ => inferInstance⟩
  cases n with
  | zero => exact TopologicalSpace.not_isNConnected_zero_sphere_zero (h 0)
  | succ n => exact TopologicalSpace.not_isNConnected_succ_sphere n (h _)

/-- A map from a homotopy `(r - 1)`-sphere to a sphere of larger dimension is null-homotopic. -/
theorem _root_.TopComb.HomotopySphere.HasIndex.nullhomotopic {T : Type} [TopologicalSpace T]
    {r m : ℕ} (hT : HasIndex T r)
    (hr : r < m + 1) (f : C(T, Model (m + 1))) : f.Nullhomotopic := by
  obtain ⟨e⟩ := hT
  suffices h : (f.comp e.invFun).Nullhomotopic by
    obtain ⟨c, hc⟩ := h
    have h1 := (ContinuousMap.Homotopic.refl f).comp e.left_inv
    have h2 := hc.comp (ContinuousMap.Homotopic.refl e.toFun)
    exact ⟨c, h1.symm.trans h2⟩
  generalize f.comp e.invFun = g
  obtain ⟨c⟩ := nonempty_model m
  rcases r with - | - | r
  · have := empty_model
    exact ⟨c, homotopic_of_eq fun x => isEmptyElim x⟩
  · have : PathConnectedSpace (Model (m + 1)) := by
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact TopologicalSpace.isNConnected_zero_iff_pathConnectedSpace.mp
        ((TopologicalSpace.isNConnected_sphere m).mono (Nat.zero_le _))
    obtain ⟨b⟩ := ConeCohomology.hasIndex_bool
    have h : (g.comp b.toFun).Homotopic (ContinuousMap.const _ c) := by
      let γ : ∀ i, Path (g (b.toFun i)) c := fun i => PathConnectedSpace.somePath _ _
      exact ⟨{ toFun := fun p => γ p.2 p.1
               continuous_toFun := continuous_prod_of_discrete_right.mpr fun i => (γ i).continuous
               map_zero_left := fun i => (γ i).source
               map_one_left := fun i => (γ i).target }⟩
    have h1 := (ContinuousMap.Homotopic.refl g).comp b.right_inv
    exact ⟨c, h1.symm.trans (h.comp (ContinuousMap.Homotopic.refl b.invFun))⟩
  · exact nullhomotopic_sphere_of_lt (n := r + 1) (by omega) (by omega)
      finrank_euclideanSpace_fin finrank_euclideanSpace_fin g

variable [TopologicalSpace G] [DiscreteTopology G] {d : Subgroup G → ℕ}

/-- The fixed set `X^H` is contained in the skeleton of its dimension. -/
theorem Geometric.fixedPoints_subset (h : Geometric X d) (K : GCWComplex.{0, 0} G (univ : Set X))
    (H : Subgroup G) : fixedPoints H X ⊆ K.skeletonLT (d H) := by
  have := h.toGeneralized.t2Space
  have := h.continuous
  have hK := K.isCellularAction
  have hs := fun n => K.coe_skeletonLT_toRelCWComplex n
  let _ := K.toCWComplex
  intro x hx
  have hx' : x ∈ (univ : Set X) := trivial
  rw [← CWComplex.iUnion_openCell_eq_complex (C := (univ : Set X))] at hx'
  obtain ⟨n, j, hj⟩ := mem_iUnion₂.mp hx'
  have h1 := (hK.hasCoveringDimLT_fixedPoints_iff H (d H)).mp
    (hasExpectedDimension_iff.mp (h.dimension H (isClosed_discrete _))).1 n j
    (hK.openCell_subset_fixedPoints ⟨x, hx, hj⟩)
  rw [← hs]
  exact RelCWComplex.skeletonLT_mono (by exact_mod_cast h1)
    (RelCWComplex.openCell_subset_skeletonLT n j hj)

/-- The dimension of a union of fixed sets of dimension less than `k` is less than `k`. -/
theorem Geometric.le_of_subset (h : Geometric X d) (K : GCWComplex.{0, 0} G (univ : Set X))
    {H : Subgroup G} {k : ℕ} (hk : fixedPoints H X ⊆ K.skeletonLT k) : d H ≤ k := by
  have := h.toGeneralized.t2Space
  have := h.continuous
  have hK := K.isCellularAction
  have hs := fun n => K.coe_skeletonLT_toRelCWComplex n
  let _ := K.toCWComplex
  by_contra hd
  refine (hasExpectedDimension_iff.mp (h.dimension H (isClosed_discrete _))).2 k (not_le.mp hd) ?_
  refine (hK.hasCoveringDimLT_fixedPoints_iff H k).mpr fun n j hj => ?_
  obtain ⟨x, hx⟩ := RelCWComplex.openCell_nonempty (C := (univ : Set X)) n j
  have h1 := hk (hj hx)
  rw [← hs] at h1
  by_contra hn
  exact disjoint_left.mp (RelCWComplex.disjoint_skeletonLT_openCell
    (by exact_mod_cast not_lt.mp hn)) h1 hx

/-- The dimension of `X^H` is zero, in the convention used here, if and only if `X^H` is empty. -/
theorem Geometric.dim_eq_zero_iff (h : Geometric X d) {H : Subgroup G} :
    d H = 0 ↔ fixedPoints H X = ∅ := by
  rw [(h.spheres H (isClosed_discrete _)).zero_iff, isEmpty_coe_sort]

/-- The dimension of the fixed sets decreases when the group increases. -/
theorem Geometric.antitone (h : Geometric X d) {H K : Subgroup G} (hle : H ≤ K) : d K ≤ d H := by
  obtain ⟨C, -⟩ := h.bounded
  exact h.le_of_subset C fun x hx => h.fixedPoints_subset C H fun g => hx ⟨g, hle g.2⟩

variable [Finite G]

omit [Finite G] in
/-- A homotopy representation has two points in each fixed set of dimension zero. -/
theorem Geometric.exists_equiv_bool (h : Geometric X d) {H : Subgroup G} (hd : d H = 1) :
    Nonempty (fixedPoints H X ≃ Bool) ∧ DiscreteTopology (fixedPoints H X) := by
  have := h.toGeneralized.t2Space
  have := h.continuous
  obtain ⟨K, -⟩ := h.bounded
  have hs := K.coe_skeletonLT_toRelCWComplex 1
  have hD : DiscreteTopology (fixedPoints H X) := by
    let _ := K.toCWComplex
    have h1 : DiscreteTopology (↑(RelCWComplex.skeletonLT (univ : Set X) ((1 : ℕ) : ℕ∞))) :=
      inferInstance
    refine DiscreteTopology.of_subset h1 ?_
    have := h.fixedPoints_subset K H
    rw [hd] at this
    exact this.trans hs.ge
  refine ⟨?_, hD⟩
  have hc {S T : Type} [TopologicalSpace S] [TopologicalSpace T] [DiscreteTopology T]
      {f g : C(S, T)} (h : f.Homotopic g) (x : S) : f x = g x := by
    obtain ⟨F⟩ := h
    rw [← F.apply_zero, ← F.apply_one]
    exact (F.continuous.comp (by fun_prop :
      Continuous fun t : I => (t, x))).isConst_of_preconnectedSpace _ _
  have hi : HasIndex (fixedPoints H X) 1 := hd ▸ h.spheres H (isClosed_discrete _)
  let e := hi.some.trans ConeCohomology.hasIndex_bool.some.symm
  exact ⟨⟨e, e.invFun, hc e.left_inv, hc e.right_inv⟩⟩

/-- **Proposition II(10.12).** If `H ≤ K` and the fixed sets `X^H` and `X^K` have the same
dimension, the inclusion `X^K ⊆ X^H` is a homotopy equivalence. -/
theorem Geometric.exists_homotopyEquiv_inclusion (h : Geometric X d) {H K : Subgroup G}
    (hle : H ≤ K) (hd : d H = d K) :
    ∃ e : HomotopyEquiv (fixedPoints K X) (fixedPoints H X), e.toFun = fixedInclusion X hle := by
  classical
  have := h.toGeneralized.t2Space
  have := h.continuous
  have hH := h.spheres H (isClosed_discrete _)
  have hK := h.spheres K (isClosed_discrete _)
  rcases hm : d H with - | - | m
  · rw [hm] at hH
    rw [← hd, hm] at hK
    have := hH.zero_iff.mp rfl
    have := hK.zero_iff.mp rfl
    exact ⟨Homeomorph.empty.toHomotopyEquiv, ContinuousMap.ext fun x => isEmptyElim x⟩
  · obtain ⟨⟨a⟩, h1⟩ := h.exists_equiv_bool hm
    obtain ⟨⟨b⟩, h2⟩ := h.exists_equiv_bool (hd ▸ hm)
    have := Finite.of_equiv _ a.symm
    have hb : Function.Bijective (fixedInclusion X hle) :=
      Function.Injective.bijective_of_nat_card_le
        (fun x y hxy => Subtype.ext (congrArg (fun z : fixedPoints H X => (z : X)) hxy))
        ((Nat.card_congr a).trans (Nat.card_congr b).symm).le
    exact ⟨(Homeomorph.mk (Equiv.ofBijective _ hb)).toHomotopyEquiv, rfl⟩
  · obtain ⟨C, -⟩ := h.bounded
    rw [hm] at hH
    rw [← hd, hm] at hK
    obtain ⟨r⟩ := hK
    let κ : X → Model (m + 2) := fun x => if hx : x ∈ fixedPoints K X then r ⟨x, hx⟩ else
      (nonempty_model (m + 1)).some
    have hκ (x : fixedPoints K X) : κ x = r x := dite_eq_left x.2
    obtain ⟨f, hf, hfκ⟩ := exists_extend_isotropyIn C (IsUpperSet.Ici K) (IsUpperSet.Ici H)
      (Ici_subset_Ici.mpr hle) (m := m + 1) (by
        rw [isotropyIn_Ici, ← hm]
        exact h.fixedPoints_subset C H) (subsingleton_homotopyGroup_model _) κ (by
        rw [isotropyIn_Ici, continuousOn_iff_continuous_domRestrict]
        exact r.continuous.congr fun x => (hκ x).symm)
    rw [isotropyIn_Ici] at hf hfκ
    obtain ⟨e, he⟩ := exists_homotopyEquiv_of_comp
      (E := EuclideanSpace ℝ (Fin (m + 2))) (by simp) (fixedInclusion X hle)
      ⟨_, hf.domRestrict⟩ ⟨r⟩ hH ⟨r, funext fun x => ((hfκ x x.2).trans (hκ x)).symm⟩
    exact ⟨e, DFunLike.coe_injective he⟩

/-- **Proposition II(10.13).** If `H ≤ K` and `H ≤ L` and `X^K`, `X^L` have the same dimension as
`X^H`, so has the fixed set of the group `⟨K, L⟩`. -/
theorem Geometric.dim_sup (h : Geometric X d) {H K L : Subgroup G} (hK : H ≤ K) (hL : H ≤ L)
    (hdK : d K = d H) (hdL : d L = d H) : d (K ⊔ L) = d H := by
  classical
  have := h.toGeneralized.t2Space
  have := h.continuous
  obtain ⟨C, -⟩ := h.bounded
  by_contra hne
  have hlt := lt_of_le_of_ne (h.antitone (hK.trans le_sup_left)) hne
  obtain ⟨m, hm⟩ : ∃ m, d H = m + 1 := ⟨d H - 1, by omega⟩
  have hiK := h.spheres K (isClosed_discrete _)
  have hiH := h.spheres H (isClosed_discrete _)
  rw [hdK, hm] at hiK
  rw [hm] at hiH
  obtain ⟨r⟩ := hiK
  -- the homotopy equivalence `r : X^K → S^m` is homotopic to a map which is constant on `X^⟨K, L⟩`
  obtain ⟨c, ⟨F⟩⟩ := (h.spheres (K ⊔ L) (isClosed_discrete _)).nullhomotopic (hm ▸ hlt)
    (r.toFun.comp (fixedInclusion X le_sup_left))
  let φ : I × X → Model (m + 1) := fun p =>
    if hx : p.2 ∈ fixedPoints (K ⊔ L : Subgroup G) X then F (p.1, ⟨p.2, hx⟩) else
      if hx : p.2 ∈ fixedPoints K X then r ⟨p.2, hx⟩ else c
  have hφM (t : I) (x : fixedPoints (K ⊔ L : Subgroup G) X) : φ (t, x) = F (t, x) :=
    dite_eq_left x.2
  have hφK (x : fixedPoints K X) : φ (0, x) = r x := by
    by_cases hx : (x : X) ∈ fixedPoints (K ⊔ L : Subgroup G) X
    · exact (hφM 0 ⟨x, hx⟩).trans (F.apply_zero _)
    · exact (dite_eq_right hx).trans (dite_eq_left x.2)
  have hKc := isClosed_fixedPoints_of_subgroup (X := X) K
  have hLc := isClosed_fixedPoints_of_subgroup (X := X) L
  have hMc := isClosed_fixedPoints_of_subgroup (X := X) (K ⊔ L)
  obtain ⟨Φ, hΦ, hΦφ⟩ := exists_extend_homotopy_isotropyIn C (IsUpperSet.Ici (K ⊔ L))
    (IsUpperSet.Ici K) (Ici_subset_Ici.mpr le_sup_left) φ (by
      rw [isotropyIn_Ici, isotropyIn_Ici]
      refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_singleton.prod hKc)
        (isClosed_univ.prod hMc)
      · have h1 : ContinuousOn (fun p : I × X => φ (0, p.2)) ({0} ×ˢ fixedPoints K X) := by
          refine ContinuousOn.comp (g := fun x => φ (0, x)) (t := fixedPoints K X) ?_
            continuousOn_snd fun p hp => hp.2
          rw [continuousOn_iff_continuous_domRestrict]
          exact r.continuous.congr fun x => (hφK x).symm
        exact h1.congr fun p hp => by rw [← (show p.1 = 0 from hp.1)]
      · rw [continuousOn_iff_continuous_domRestrict]
        have h1 : Continuous fun p : (univ ×ˢ fixedPoints (K ⊔ L : Subgroup G) X : Set (I × X)) =>
            F (p.1.1, ⟨p.1.2, p.2.2⟩) := by fun_prop
        exact h1.congr fun p => (hφM p.1.1 ⟨p.1.2, p.2.2⟩).symm)
  rw [isotropyIn_Ici] at hΦ
  simp only [isotropyIn_Ici] at hΦφ
  let g₁ : C(fixedPoints K X, Model (m + 1)) := ⟨fun x => Φ (1, x),
    hΦ.comp_continuous (by fun_prop) fun x => ⟨mem_univ _, x.2⟩⟩
  have hg₁ : g₁.Homotopic r.toFun := ContinuousMap.Homotopic.symm ⟨
    { toFun := fun p => Φ (p.1, p.2)
      continuous_toFun := hΦ.comp_continuous (by fun_prop) fun p => ⟨mem_univ _, p.2.2⟩
      map_zero_left := fun x => (hΦφ (0, x) (.inl ⟨rfl, x.2⟩)).trans (hφK x)
      map_one_left := fun x => rfl }⟩
  have hgc (x : X) (hx : x ∈ fixedPoints (K ⊔ L : Subgroup G) X) : Φ (1, x) = c :=
    (hΦφ (1, x) (.inr ⟨mem_univ _, hx⟩)).trans ((hφM 1 ⟨x, hx⟩).trans (F.apply_one _))
  -- glue with the constant map on `X^L`
  let κ : X → Model (m + 1) := fun x => if x ∈ fixedPoints K X then Φ (1, x) else c
  have hκL (x : X) (hx : x ∈ fixedPoints L X) : κ x = c := by
    by_cases hxK : x ∈ fixedPoints K X
    · refine (ite_eq_left hxK).trans (hgc x ?_)
      have h1 : K ⊔ L ≤ stabilizer G x := sup_le (fun g hg => hxK ⟨g, hg⟩) fun g hg => hx ⟨g, hg⟩
      exact fun g => h1 g.2
    · exact ite_eq_right hxK
  have hu : isotropyIn (X := X) (Ici K ∪ Ici L) = fixedPoints K X ∪ fixedPoints L X := by
    rw [← isotropyIn_Ici, ← isotropyIn_Ici]
    rfl
  obtain ⟨f, hf, hfκ⟩ := exists_extend_isotropyIn C ((IsUpperSet.Ici K).union (IsUpperSet.Ici L))
    (IsUpperSet.Ici H) (union_subset (Ici_subset_Ici.mpr hK) (Ici_subset_Ici.mpr hL)) (m := m) (by
      rw [isotropyIn_Ici, ← hm]
      exact h.fixedPoints_subset C H) (subsingleton_homotopyGroup_model _) κ (by
      rw [hu]
      refine ContinuousOn.union_of_isClosed ?_ (continuousOn_const.congr hκL) hKc hLc
      exact (hΦ.comp (f := fun x => (1, x)) (by fun_prop)
        fun x hx => ⟨mem_univ _, hx⟩).congr fun x hx => ite_eq_left hx)
  rw [isotropyIn_Ici] at hf
  rw [hu] at hfκ
  let f' : C(fixedPoints H X, Model (m + 1)) := ⟨_, hf.domRestrict⟩
  have h1 : ∃ e : HomotopyEquiv (fixedPoints H X) (Model (m + 1)), e.toFun = f' := by
    refine Nerve.exists_homotopyEquiv_of_comp_right
      (h.exists_homotopyEquiv_inclusion hK hdK.symm) ?_
    obtain ⟨e, he⟩ := Nerve.exists_homotopyEquiv_of_homotopic r g₁ hg₁
    exact ⟨e, ContinuousMap.ext fun x => (congrFun he x).trans
      ((hfκ x (.inl x.2)).trans (ite_eq_left x.2)).symm⟩
  obtain ⟨e₁, he₁⟩ := h1
  obtain ⟨e₂, he₂⟩ := h.exists_homotopyEquiv_inclusion hL hdL.symm
  refine HasIndex.not_homotopyEquiv_const (n := m) ⟨.refl _⟩ (e₂.trans e₁) (c := c) fun x => ?_
  change e₁.toFun (e₂.toFun x) = c
  rw [he₁, he₂]
  exact (hfκ x (.inr x.2)).trans (hκL x x.2)

/-- The group `Ĥ` generated by all `K ≥ H` with `d(K) = d(H)`. -/
def dimHull (d : Subgroup G → ℕ) (H : Subgroup G) : Subgroup G := sSup {K | H ≤ K ∧ d K = d H}

/-- **Proposition II(10.14).** The group `Ĥ` is the largest of the groups `K ≥ H` with
`d(K) = d(H)`. -/
theorem Geometric.isGreatest_dimHull (h : Geometric X d) (H : Subgroup G) :
    IsGreatest {K | H ≤ K ∧ d K = d H} (dimHull d H) := by
  refine ⟨?_, fun K hK => le_sSup hK⟩
  refine SupClosed.sSup_mem_of_nonempty ?_ (toFinite _) ⟨H, le_rfl, rfl⟩ Subset.rfl
  exact fun K hK L hL => ⟨hK.1.trans le_sup_left, h.dim_sup hK.1 hL.1 hK.2 hL.2⟩

/-- **Proposition II(10.14)**, second part. If `X^H` is not empty, `Ĥ` is an isotropy group. For
finite `G` the group `WH` is finite. -/
theorem Geometric.exists_stabilizer_eq_dimHull (h : Geometric X d) {H : Subgroup G}
    (hH : 0 < d H) : ∃ x : X, stabilizer G x = dimHull d H := by
  have hG := h.isGreatest_dimHull H
  obtain ⟨C, -⟩ := h.bounded
  by_contra! hne
  have h1 : d (dimHull d H) ≤ d H - 1 := by
    refine h.le_of_subset C fun x hx => ?_
    have h2 : dimHull d H ≤ stabilizer G x := fun g hg => hx ⟨g, hg⟩
    have h3 : d (stabilizer G x) < d H := by
      refine lt_of_le_of_ne (h.antitone (hG.1.1.trans h2)) fun h4 => ?_
      exact hne x (le_antisymm (hG.2 ⟨hG.1.1.trans h2, h4⟩) h2)
    exact C.skeletonLT_mono (Nat.le_sub_one_of_lt h3) (h.fixedPoints_subset C _
      fun g => (g.2 : g.1 • x = x))
  have := hG.1.2
  omega

end TopComb.HomotopyRep
