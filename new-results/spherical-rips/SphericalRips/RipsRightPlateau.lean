import SphericalRips.RipsRightCompare
import SphericalRips.RipsRightLevel
import SphericalRips.RipsJoinDecThm

/-!
# The homotopy type on a stationary-free interval right of a critical bound

Manuscript, Corollary `cor:rightplateau`: *in the situation of Proposition `prop:right`, suppose
that for some `m` the inclusions `B_m(t) ↪ B_N(t)` are homotopy equivalences for all `N ≥ m`, and
that `B_m(t)` has the homotopy type of a CW complex. Then `Z_r ≃ B_m(t)` and
`VR(S^n; r) ≃ S^n ∗ B_m(t)` for every `r ∈ (t, t + δ)`, and all inclusions between these scales
are homotopy equivalences.*

Here the law spaces are the non-merging spaces `B'_N` (module `RipsLawQuot`), the passage right
of `t` is a hypothesis in the form delivered by `bLaw_right_rigid` (module `RipsRightLevel`), and
the comparison with the zero slice is `bLaw_compare` (module `RipsRightCompare`).

* `right_plateau_zSlice`: `B'_m(t) ≃ Z_r`;
* `right_plateau`: `|VR(S^n; r)| ≃ S^n ∗ B'_m(t)`;
* `right_plateau_incl`: the inclusions `|VR(S^n; r)| ↪ |VR(S^n; r')|` are homotopy equivalences;
* tools: `HomotopyEquiv.ofHomotopic` (a map homotopic to a homotopy equivalence is one),
  `joinHomotopyEquivRight` (joins are homotopy invariant in the second factor),
  `bLaw_compare_natural` (the comparison maps commute with the inclusions `Z_r ⊆ Z_{r'}`).
-/

noncomputable section

open Set Finset Topology Real TopComb TopComb.Rips AbstractSimplicialComplex
open scoped RealInnerProductSpace unitInterval ContinuousMap

namespace SphericalRips.Law

open JoinDec

/-! ## Homotopy-equivalence tools -/

section Tools

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A map homotopic to a homotopy equivalence is a homotopy equivalence. -/
def HomotopyEquiv.ofHomotopic (e : X ≃ₕ Y) (f : C(X, Y)) (h : f.Homotopic e.toFun) : X ≃ₕ Y where
  toFun := f
  invFun := e.invFun
  left_inv := ((ContinuousMap.Homotopic.refl e.invFun).comp h).trans e.left_inv
  right_inv := (h.comp (ContinuousMap.Homotopic.refl e.invFun)).trans e.right_inv

theorem HomotopyEquiv.ofHomotopic_toFun (e : X ≃ₕ Y) (f : C(X, Y)) (h : f.Homotopic e.toFun) :
    (HomotopyEquiv.ofHomotopic e f h).toFun = f := rfl

/-- Homotopic maps `Y → Y'` induce homotopic maps of the joins with `X`. -/
theorem join_homotopic_map_right {Y' : Type*} [TopologicalSpace Y'] {f f' : C(Y, Y')}
    (h : f.Homotopic f') :
    (QuotientJoin.map (ContinuousMap.id X) f).Homotopic (QuotientJoin.map (.id X) f') := by
  obtain ⟨H⟩ := h
  let F : QuotientJoin X Y × I → QuotientJoin X Y' :=
    fun q => QuotientJoin.map (.id X) (H.curry q.2) q.1
  have hF : Continuous F := QuotientJoin.continuous_of_continuous_mk_prod (by
    change Continuous fun q : (X × Y × I) × I =>
      QuotientJoin.mk (q.1.1, H (q.2, q.1.2.1), q.1.2.2)
    exact QuotientJoin.continuous_mk.comp (by fun_prop))
  refine ⟨⟨⟨fun q => F (q.2, q.1), hF.comp continuous_swap⟩, fun z => ?_, fun z => ?_⟩⟩
  · obtain ⟨p, rfl⟩ := QuotientJoin.exists_mk z
    exact congrArg (fun y => QuotientJoin.mk (p.1, y, p.2.2)) (H.apply_zero p.2.1)
  · obtain ⟨p, rfl⟩ := QuotientJoin.exists_mk z
    exact congrArg (fun y => QuotientJoin.mk (p.1, y, p.2.2)) (H.apply_one p.2.1)

theorem join_map_comp {Y' Y'' : Type*} [TopologicalSpace Y'] [TopologicalSpace Y'']
    (f : C(Y, Y')) (g : C(Y', Y'')) :
    QuotientJoin.map (ContinuousMap.id X) (g.comp f) =
      (QuotientJoin.map (.id X) g).comp (QuotientJoin.map (.id X) f) := by
  ext z
  obtain ⟨p, rfl⟩ := QuotientJoin.exists_mk z
  rfl

theorem join_map_id : QuotientJoin.map (ContinuousMap.id X) (ContinuousMap.id Y) =
    ContinuousMap.id (QuotientJoin X Y) := by
  ext z
  obtain ⟨p, rfl⟩ := QuotientJoin.exists_mk z
  rfl

/-- **Joins are homotopy invariant in the second factor.** -/
def joinHomotopyEquivRight (X : Type*) [TopologicalSpace X] {Y' : Type*} [TopologicalSpace Y']
    (e : Y ≃ₕ Y') : QuotientJoin X Y ≃ₕ QuotientJoin X Y' where
  toFun := QuotientJoin.map (.id X) e.toFun
  invFun := QuotientJoin.map (.id X) e.invFun
  left_inv := by
    have h := join_homotopic_map_right (X := X) e.left_inv
    rwa [join_map_comp, join_map_id] at h
  right_inv := by
    have h := join_homotopic_map_right (X := X) e.right_inv
    rwa [join_map_comp, join_map_id] at h

end Tools

/-! ## Naturality of the comparison -/

variable {n : ℕ} {D : Set (GeoSphere n)}

/-- **Naturality of the comparison maps** (Lemma `lem:compare`): for `t < r ≤ r'`, maps
`B'_m(t) → Z_r` and `B'_m(t) → Z_{r'}` moving the supports of the merged laws by less than
`(r - t)/4` and `(r' - t)/4` become homotopic in `Z_{r'}`. -/
theorem bLaw_compare_natural {t r r' : ℝ} (h0 : 0 < r) (h0' : 0 < r') (ht0 : 0 ≤ t)
    (htπ : t ≤ π) (htr : t < r) (hrr : r ≤ r') {m : ℕ} (hαt : BandParam (n + 1) (-cos t))
    (J₁ : C(BLaw (n + 1) m (-cos t) (fun _ => True), zSlice D r h0))
    (J₂ : C(BLaw (n + 1) m (-cos t) (fun _ => True), zSlice D r' h0'))
    (h₁ : ∀ k, ∀ d ∈ (J₁ k).1.1.support, ∃ x ∈ (mergeB k).weights.support,
      dist (d : GeoSphere n) x < (r - t) / 4)
    (h₂ : ∀ k, ∀ d ∈ (J₂ k).1.1.support, ∃ x ∈ (mergeB k).weights.support,
      dist (d : GeoSphere n) x < (r' - t) / 4) :
    ((zMap (ED D) (vietorisRipsComplex_mono D h0 h0' hrr)).comp J₁).Homotopic J₂ := by
  classical
  have : CompactSpace (BLaw (n + 1) m (-cos t) fun _ => True) :=
    compactSpace_bLaw hαt (cClosed_true _ hαt)
  have hc₁ : Continuous fun k => ((zMap (ED D) (vietorisRipsComplex_mono D h0 h0' hrr)).comp
      J₁ k).1 := continuous_subtype_val.comp (ContinuousMap.continuous _)
  obtain ⟨W₁, hW₁⟩ := exists_finset_support_subset_of_isCompact (isCompact_range hc₁)
  obtain ⟨W₂, hW₂⟩ := exists_finset_support_subset_of_isCompact
    (isCompact_range (continuous_subtype_val.comp J₂.continuous))
  refine zslice_homotopic _ J₂ (W₁ ∪ W₂) (fun k => (hW₁ _ (mem_range_self k)).trans
    Finset.subset_union_left) (fun k => (hW₂ _ (mem_range_self k)).trans
    Finset.subset_union_right) fun k => ?_
  refine face_of_near h0' (S := ((mergeB k).weights.support : Set (GeoSphere n)))
    (a := (r' - t) / 4) (c := t) ?_ (fun d hd => ?_)
    (fun x hx y hy => (mergeB_mem_lawSpace ht0 htπ k).2.2 x hx y hy) (by linarith)
  · exact ((vietorisRipsComplex D r' h0').isRelLowerSet_faces (support_mem _ _)).1
  · rcases Finset.mem_union.1 hd with hd | hd
    · obtain ⟨x, hx, hdx⟩ := h₁ k d hd
      exact ⟨x, hx, by linarith⟩
    · exact h₂ k d hd

/-! ## The corollary -/

section Plateau

variable {t ε : ℝ} {m : ℕ}

/-- The hypotheses of Corollary `cor:rightplateau` for the non-merging law spaces: closed bounds
in `[t, t + ε)` are in the band; the label inclusions `B'_m(t) → B'_N(t)` (`N ≥ m`) are homotopy
equivalences preserving laws; and the level inclusions `B'_N(t) ↪ B'_N(b)`, `b ∈ (t, t + ε)`,
are homotopy equivalences (Proposition `prop:right`). -/
structure RightPlateauHyp (n : ℕ) (t ε : ℝ) (m : ℕ) : Prop where
  t_pos : zeta n < t
  le_pi : t + ε ≤ π
  band : ∀ b, t ≤ b → b < t + ε → BandParam (n + 1) (-cos b)
  pad : ∀ N, m ≤ N → ∃ e : (BLaw (n + 1) m (-cos t) fun _ => True) ≃ₕ
    (BLaw (n + 1) N (-cos t) fun _ => True), ∀ k, (e.toFun k).key = k.key
  right : ∀ N b, t < b → b < t + ε → ∃ e : (BLaw (n + 1) N (-cos t) fun _ => True) ≃ₕ
    (BLaw (n + 1) N (-cos b) fun _ => True), ∀ q, (e.toFun q).key = q.key

theorem RightPlateauHyp.t_nonneg (H : RightPlateauHyp n t ε m) : 0 ≤ t :=
  (arccos_nonneg _).trans H.t_pos.le

theorem RightPlateauHyp.exists_equiv (H : RightPlateauHyp n t ε m) {r : ℝ} (hr : r ≤ t + ε) :
    ∀ N, m ≤ N → ∀ b, t ≤ b → b < r →
      ∃ e : (BLaw (n + 1) m (-cos t) fun _ => True) ≃ₕ (BLaw (n + 1) N (-cos b) fun _ => True),
        ∀ k, (e.toFun k).key = k.key := by
  intro N hN b htb hbr
  obtain ⟨e₁, he₁⟩ := H.pad N hN
  rcases htb.lt_or_eq with htb | rfl
  · obtain ⟨e₂, he₂⟩ := H.right N b htb (hbr.trans_le hr)
    exact ⟨e₁.trans e₂, fun k => (he₂ _).trans (he₁ k)⟩
  · exact ⟨e₁, he₁⟩

variable (D) in
/-- The comparison map `B'_m(t) → Z_r` and its properties, for `r ∈ (t, t + ε)`. -/
theorem RightPlateauHyp.compare (H : RightPlateauHyp n t ε m) (hD : IsGenPos D) {r : ℝ}
    (h0 : 0 < r) (htr : t < r) (hr : r < t + ε)
    [TauCeti.CWType (BLaw (n + 1) m (-cos t) fun _ => True)] :
    ∃ J : C(BLaw (n + 1) m (-cos t) (fun _ => True), zSlice D r h0),
      (∀ k, ∀ d ∈ (J k).1.1.support, ∃ x ∈ (mergeB k).weights.support,
        dist (d : GeoSphere n) x < (r - t) / 4) ∧
      ∃ e : (BLaw (n + 1) m (-cos t) fun _ => True) ≃ₕ zSlice D r h0, e.toFun = J :=
  bLaw_compare hD H.t_nonneg htr (by linarith [H.le_pi])
    (fun b h1 h2 => H.band b h1 (h2.trans hr)) (H.exists_equiv hr.le)

/-- **Corollary `cor:rightplateau`, zero slice**: `B'_m(t) ≃ Z_r` for `r ∈ (t, t + ε)`. -/
theorem right_plateau_zSlice (H : RightPlateauHyp n t ε m) (hD : IsGenPos D) {r : ℝ}
    (h0 : 0 < r) (htr : t < r) (hr : r < t + ε)
    [TauCeti.CWType (BLaw (n + 1) m (-cos t) fun _ => True)] :
    Nonempty ((BLaw (n + 1) m (-cos t) fun _ => True) ≃ₕ zSlice D r h0) := by
  obtain ⟨J, -, e, -⟩ := H.compare D hD h0 htr hr
  exact ⟨e⟩

/-- **Corollary `cor:rightplateau`**: `|VR(S^n; r)| ≃ S^n ∗ B'_m(t)` for `r ∈ (t, t + ε)`. -/
theorem right_plateau (H : RightPlateauHyp n t ε m) {r : ℝ} (h0 : 0 < r) (htr : t < r)
    (hr : r < t + ε) [TauCeti.CWType (BLaw (n + 1) m (-cos t) fun _ => True)] :
    Nonempty (Realization (vietorisRipsComplex (GeoSphere n) r h0) ≃ₕ
      QuotientJoin (TopComb.Examples.Sphere n) (BLaw (n + 1) m (-cos t) fun _ => True)) := by
  obtain ⟨D, hD⟩ := exists_isGenPos (n := n)
  obtain ⟨e⟩ := right_plateau_zSlice (D := D) H hD h0 htr hr
  obtain ⟨j⟩ := thm_join hD (H.t_pos.trans htr) h0
  exact ⟨j.trans (joinHomotopyEquivRight _ e.symm)⟩

/-- **Corollary `cor:rightplateau`, inclusions**: for `t < r ≤ r' < t + ε` the inclusion
`|VR(S^n; r)| ↪ |VR(S^n; r')|` is a homotopy equivalence. -/
theorem right_plateau_incl (H : RightPlateauHyp n t ε m) {r r' : ℝ} (h0 : 0 < r) (h0' : 0 < r')
    (htr : t < r) (hrr : r ≤ r') (hr' : r' < t + ε)
    [TauCeti.CWType (BLaw (n + 1) m (-cos t) fun _ => True)] :
    ∃ e : Realization (vietorisRipsComplex (GeoSphere n) r h0) ≃ₕ
        Realization (vietorisRipsComplex (GeoSphere n) r' h0'),
      e.toFun = ⟨realizationMap (vietorisRipsComplex_mono _ h0 h0' hrr),
        continuous_realizationMap _⟩ := by
  obtain ⟨D, hD⟩ := exists_isGenPos (n := n)
  have hαt := H.band t le_rfl (by linarith)
  have htπ : t ≤ π := by linarith [H.le_pi]
  obtain ⟨J₁, hJ₁, e₁, he₁⟩ := H.compare D hD h0 htr (hrr.trans_lt hr')
  obtain ⟨J₂, hJ₂, e₂, he₂⟩ := H.compare D hD h0' (htr.trans_le hrr) hr'
  set zM := zMap (ED D) (vietorisRipsComplex_mono D h0 h0' hrr)
  -- `zM` is homotopic to the homotopy equivalence `e₂ ∘ e₁⁻¹`
  have hnat := bLaw_compare_natural h0 h0' H.t_nonneg htπ htr hrr hαt J₁ J₂ hJ₁ hJ₂
  have hz : zM.Homotopic (e₁.symm.trans e₂).toFun := by
    have h1 : (zM.comp (e₁.toFun.comp e₁.invFun)).Homotopic zM := by
      have := (ContinuousMap.Homotopic.refl zM).comp e₁.right_inv
      rwa [ContinuousMap.comp_id] at this
    have h2 : (zM.comp (e₁.toFun.comp e₁.invFun)).Homotopic (e₂.toFun.comp e₁.invFun) := by
      rw [he₁, he₂, ← ContinuousMap.comp_assoc]
      exact hnat.comp (ContinuousMap.Homotopic.refl _)
    exact h1.symm.trans h2
  set eZ := HomotopyEquiv.ofHomotopic (e₁.symm.trans e₂) zM hz
  set eJ := joinHomotopyEquivRight (TopComb.Examples.Sphere n) eZ
  set φ := joinEquiv hD h0 (H.t_pos.trans htr)
  set φ' := joinEquiv hD h0' (H.t_pos.trans (htr.trans_le hrr))
  have hN := joinEquiv_natural hD h0 h0' (H.t_pos.trans htr) (H.t_pos.trans (htr.trans_le hrr))
    hrr
  set incl : C(Realization (vietorisRipsComplex (GeoSphere n) r h0),
      Realization (vietorisRipsComplex (GeoSphere n) r' h0')) :=
    ⟨realizationMap (vietorisRipsComplex_mono _ h0 h0' hrr), continuous_realizationMap _⟩
  have hinc : incl.Homotopic (φ.trans (eJ.trans φ'.symm)).toFun := by
    have h1 : incl.Homotopic (φ'.invFun.comp (φ'.toFun.comp incl)) := by
      have := (φ'.left_inv.comp (ContinuousMap.Homotopic.refl incl)).symm
      rwa [ContinuousMap.id_comp, ContinuousMap.comp_assoc] at this
    have h2 : (φ'.invFun.comp (φ'.toFun.comp incl)).Homotopic
        (φ'.invFun.comp (eJ.toFun.comp φ.toFun)) :=
      (ContinuousMap.Homotopic.refl φ'.invFun).comp hN
    exact h1.trans h2
  exact ⟨HomotopyEquiv.ofHomotopic _ incl hinc, rfl⟩

end Plateau

end SphericalRips.Law
