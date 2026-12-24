module

public import PaperLib.AlgebraicTopology.Sphere.MooreBouquet
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
public import TopComb.Morse.SimplicialRealization

@[expose] public section

/-!
# Acyclic matchings and wedges of spheres

If an acyclic matching on a finite CW complex has one critical vertex and all its other critical
cells have the same dimension `d`, then the complex is homotopy equivalent to a wedge of spheres of
dimension `d`, one for each of these critical cells.

* `TopComb.nonempty_homeomorph_sphereWedge`: a finite CW complex in which the boundary of each cell
  is contained in one vertex `w` is homeomorphic to a wedge of spheres, with one sphere for each
  cell different from `w`.
* `TopComb.PosetMatching.IsAcyclic.nonempty_homotopyEquiv_sphereWedge`: the corollary of the main
  theorem of discrete Morse theory.
* `TopComb.PosetMatching.IsAcyclic.nonempty_homotopyEquiv_sphereWedge_of_facePoset`,
  `TopComb.PosetMatching.IsAcyclic.nonempty_homotopyEquiv_sphereWedge_poly`: the forms for regular
  CW complexes and for simplicial complexes.

For `d = 0` the critical cells are the distinguished vertex and the other critical vertices, and the
wedge of `k` spheres of dimension `0` is a space of `k + 1` points.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Theorem 11.13, p. 189.
-/

open Set Metric Topology Topology.RelCWComplex TauCeti
open scoped ContinuousMap

namespace TopComb

universe u

/-- The map from a closed ball onto the sphere that collapses the boundary to the base point. -/
private noncomputable def ballCollapse (d : ℕ) (x : closedBall (0 : Fin d → ℝ) 1) :
    TopCat.sphere.{u} d :=
  TopCat.spherePoleHomeomorph.{u} d (ULift.up
    ⟨sphereTopCellMap (Fintype.card_fin (d + 1)) x, sphereTopCellMap_mem_sphere _ _⟩)

private theorem continuous_ballCollapse (d : ℕ) : Continuous (ballCollapse.{u} d) :=
  (TopCat.spherePoleHomeomorph.{u} d).continuous.comp (continuous_uliftUp.comp
    ((continuousOn_sphereTopCellMap (Fintype.card_fin (d + 1))).domRestrict.subtype_mk _))

private theorem ballCollapse_eq_basepoint_iff {d : ℕ} {x : closedBall (0 : Fin d → ℝ) 1} :
    ballCollapse.{u} d x = TopCat.sphereBasepoint d ↔ ‖(x : Fin d → ℝ)‖ = 1 := by
  have e : ballCollapse.{u} d x = TopCat.sphereBasepoint d ↔
      sphereTopCellMap (Fintype.card_fin (d + 1)) x = spherePole (Fintype.card_fin (d + 1)) := by
    rw [← TopCat.spherePoleHomeomorph_pole]
    refine (TopCat.spherePoleHomeomorph.{u} d).injective.eq_iff.trans ⟨fun h => ?_, fun h => ?_⟩
    · exact congrArg (fun z : TopCat.sphere.{u} d => z.down.1) h
    · exact ULift.ext (Subtype.ext h)
  rw [e]
  constructor
  · intro h
    by_contra hx
    have hb : (x : Fin d → ℝ) ∈ ball (0 : Fin d → ℝ) 1 :=
      mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.2) hx)
    have h' := (sphereTopCellMap (Fintype.card_fin (d + 1))).map_source
      (by rwa [sphereTopCellMap_source])
    rw [sphereTopCellMap_target] at h'
    exact h'.2 h
  · exact sphereTopCellMap_apply_of_norm_eq_one _

private theorem ballCollapse_injOn {d : ℕ} {x y : closedBall (0 : Fin d → ℝ) 1}
    (h : ballCollapse.{u} d x = ballCollapse d y) :
    x = y ∨ ‖(x : Fin d → ℝ)‖ = 1 ∧ ‖(y : Fin d → ℝ)‖ = 1 := by
  by_cases hx : ‖(x : Fin d → ℝ)‖ = 1
  · exact Or.inr ⟨hx, ballCollapse_eq_basepoint_iff.mp
      (h ▸ ballCollapse_eq_basepoint_iff.mpr hx)⟩
  have hy : ‖(y : Fin d → ℝ)‖ ≠ 1 := fun hy => hx (ballCollapse_eq_basepoint_iff.mp
    (h.trans (ballCollapse_eq_basepoint_iff.mpr hy)))
  have hball : ∀ z : closedBall (0 : Fin d → ℝ) 1, ‖(z : Fin d → ℝ)‖ ≠ 1 →
      (z : Fin d → ℝ) ∈ ball (0 : Fin d → ℝ) 1 := fun z hz =>
    mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp z.2) hz)
  have h' := congrArg (fun z : TopCat.sphere.{u} d => z.down.1)
    ((TopCat.spherePoleHomeomorph.{u} d).injective h)
  exact Or.inl (Subtype.ext ((sphereTopCellMap (Fintype.card_fin (d + 1))).injOn
    (by rw [sphereTopCellMap_source]; exact hball x hx)
    (by rw [sphereTopCellMap_source]; exact hball y hy) h'))

private theorem exists_ballCollapse_eq {d : ℕ} {z : TopCat.sphere.{u} d}
    (hz : z ≠ TopCat.sphereBasepoint d) : ∃ x, ballCollapse.{u} d x = z := by
  obtain ⟨y, rfl⟩ := (TopCat.spherePoleHomeomorph.{u} d).surjective z
  have hy : y.down.1 ∈ (sphereTopCellMap (Fintype.card_fin (d + 1))).target := by
    rw [sphereTopCellMap_target]
    refine ⟨y.down.2, fun h => hz ?_⟩
    rw [← TopCat.spherePoleHomeomorph_pole]
    exact congrArg _ (ULift.ext (Subtype.ext h))
  have hy' := (sphereTopCellMap (Fintype.card_fin (d + 1))).map_target hy
  rw [sphereTopCellMap_source] at hy'
  refine ⟨⟨_, ball_subset_closedBall hy'⟩, congrArg _ (ULift.ext (Subtype.ext ?_))⟩
  exact (sphereTopCellMap (Fintype.card_fin (d + 1))).right_inv hy

/-- Two compact Hausdorff quotients of a compact space that collapse the same subset `B` to a point
and are injective elsewhere are homeomorphic. -/
private theorem nonempty_homeomorph_of_collapse {A Y Z : Type*} [TopologicalSpace A]
    [CompactSpace A] [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z] (B : Set A)
    {f : A → Y} {g : A → Z} (hf : Continuous f) (hg : Continuous g) (hfs : Function.Surjective f)
    (hgs : Function.Surjective g) (hfB : ∀ a b, f a = f b ↔ a = b ∨ a ∈ B ∧ b ∈ B)
    (hgB : ∀ a b, g a = g b ↔ a = b ∨ a ∈ B ∧ b ∈ B) : Nonempty (Y ≃ₜ Z) := by
  have hq : IsQuotientMap f := hf.isClosedMap.isQuotientMap hf hfs
  have hfg : Function.FactorsThrough g f := fun a b h => (hgB a b).mpr ((hfB a b).mp h)
  let l : C(Y, Z) := IsQuotientMap.lift (f := ⟨f, hf⟩) hq ⟨g, hg⟩ hfg
  have hl : ∀ a, l (f a) = g a := fun a =>
    ContinuousMap.congr_fun (IsQuotientMap.lift_comp (f := ⟨f, hf⟩) hq ⟨g, hg⟩ hfg) a
  have : CompactSpace Y := hfs.compactSpace hf
  have hbij : Function.Bijective l := by
    constructor
    · intro y y' h
      obtain ⟨a, rfl⟩ := hfs y
      obtain ⟨b, rfl⟩ := hfs y'
      rw [hl, hl] at h
      exact (hfB a b).mpr ((hgB a b).mp h)
    · intro z
      obtain ⟨a, rfl⟩ := hgs z
      exact ⟨f a, hl a⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective l hbij) l.continuous⟩

/-- **CW complexes with one vertex and trivial attaching maps.** Let `C` be a finite CW complex with
a vertex `w` such that the boundary of each cell is contained in the point `w`. Then `C` is
homeomorphic to a wedge of spheres, with one sphere of dimension `m` for each `m`-cell different
from `w`. -/
theorem nonempty_homeomorph_sphereWedge {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X}
    [CWComplex C] [RelCWComplex.Finite C] {w : CellPoset C} (hw : w.dim = 0)
    (hfr : ∀ x : CellPoset C, x.frontier ⊆ w.openCell) :
    Nonempty (C ≃ₜ TopCat.sphereWedge.{u} fun x : {x : CellPoset C // x ≠ w} => x.1.dim) := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, w.openCell = {p} := by
    obtain ⟨n, e⟩ := w
    obtain rfl : n = 0 := hw
    exact ⟨_, openCell_zero_eq_singleton⟩
  let J := {x : CellPoset C // x ≠ w}
  let A := Unit ⊕ Σ x : J, closedBall (0 : Fin x.1.dim → ℝ) 1
  let B : Set A := {a | ∀ b, a = Sum.inr b → ‖(b.2 : Fin b.1.1.dim → ℝ)‖ = 1}
  have hBl : ∀ u, (Sum.inl u : A) ∈ B := fun u b h => by simp at h
  have hBr : ∀ b, (Sum.inr b : A) ∈ B ↔ ‖(b.2 : Fin b.1.1.dim → ℝ)‖ = 1 := fun b =>
    ⟨fun h => h b rfl, fun h c hc => by obtain rfl := Sum.inr_injective hc; exact h⟩
  have hpC : p ∈ C := CellPoset.mem_iff.mpr (Or.inr ⟨w, hp ▸ rfl⟩)
  let g : A → C := Sum.elim (fun _ => ⟨p, hpC⟩) fun b =>
    ⟨map b.1.1.dim b.1.1.cell b.2, closedCell_subset_complex _ _ (mem_image_of_mem _ b.2.2)⟩
  let f : A → TopCat.sphereWedge.{u} fun x : J => x.1.dim :=
    Sum.elim (fun _ => WedgeSum.base _) fun b => WedgeSum.incl _ b.1 (ballCollapse b.1.1.dim b.2)
  have hopen : ∀ b : Σ x : J, closedBall (0 : Fin x.1.dim → ℝ) 1,
      ‖(b.2 : Fin b.1.1.dim → ℝ)‖ ≠ 1 → (b.2 : Fin b.1.1.dim → ℝ) ∈ ball 0 1 := fun b hb =>
    mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp b.2.2) hb)
  have hgp : ∀ a, (g a : X) = p ↔ a ∈ B := by
    rintro (u | b)
    · exact iff_of_true rfl (hBl u)
    · rw [hBr]
      constructor
      · intro h
        by_contra hb
        have h₁ : (g (Sum.inr b) : X) ∈ b.1.1.openCell := mem_image_of_mem _ (hopen b hb)
        exact (CellPoset.disjoint_openCell b.1.2).le_bot ⟨h₁, hp ▸ h⟩
      · intro h
        exact (hp ▸ hfr b.1.1 : b.1.1.frontier ⊆ {p})
          (mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr h))
  have hfp : ∀ a, f a = WedgeSum.base _ ↔ a ∈ B := by
    rintro (u | b)
    · exact iff_of_true rfl (hBl u)
    · rw [hBr]
      exact WedgeSum.incl_eq_base_iff.trans ballCollapse_eq_basepoint_iff
  have key : ∀ {Y : Type u} (h : A → Y) (y : Y), (∀ a, h a = y ↔ a ∈ B) →
      (∀ b c : Σ x : J, closedBall (0 : Fin x.1.dim → ℝ) 1, (Sum.inr b : A) ∉ B →
        (Sum.inr c : A) ∉ B → h (Sum.inr b) = h (Sum.inr c) → b = c) →
      ∀ a a', h a = h a' ↔ a = a' ∨ a ∈ B ∧ a' ∈ B := by
    intro Y h y hy hinj a a'
    constructor
    · intro haa'
      by_cases ha : a ∈ B
      · exact Or.inr ⟨ha, (hy a').mp (haa' ▸ (hy a).mpr ha)⟩
      · have ha' : a' ∉ B := fun ha' => ha ((hy a).mp (haa' ▸ (hy a').mpr ha'))
        rcases a with u | b
        · exact (ha (hBl u)).elim
        rcases a' with u | c
        · exact (ha' (hBl u)).elim
        exact Or.inl (congrArg Sum.inr (hinj b c ha ha' haa'))
    · rintro (rfl | ⟨ha, ha'⟩)
      · rfl
      · exact ((hy a).mpr ha).trans ((hy a').mpr ha').symm
  have : _root_.Finite J := Subtype.finite
  have := TopCat.t2Space_sphereWedge.{u} fun x : J => x.1.dim
  refine nonempty_homeomorph_of_collapse B (f := g) (g := f) ?_ ?_ ?_ ?_
    (key g ⟨p, hpC⟩ (fun a => Subtype.ext_iff.trans (hgp a)) ?_) (key f _ hfp ?_)
  · refine Continuous.sumElim continuous_const (continuous_sigma fun x => ?_)
    exact (continuousOn x.1.dim x.1.cell).domRestrict.subtype_mk _
  · refine Continuous.sumElim continuous_const (continuous_sigma fun x => ?_)
    exact (WedgeSum.incl _ x).continuous.comp (continuous_ballCollapse _)
  · rintro ⟨q, hq⟩
    obtain h | ⟨x, hx⟩ := CellPoset.mem_iff.mp hq
    · exact h.elim
    · by_cases hxw : x = w
      · refine ⟨Sum.inl (), Subtype.ext ?_⟩
        rw [hxw, hp] at hx
        exact hx.symm
      · obtain ⟨y, hy, rfl⟩ := hx
        exact ⟨Sum.inr ⟨⟨x, hxw⟩, ⟨y, ball_subset_closedBall hy⟩⟩, rfl⟩
  · intro z
    induction z using WedgeSum.ind with
    | base => exact ⟨Sum.inl (), rfl⟩
    | incl x z =>
      by_cases hz : z = TopCat.sphereBasepoint x.1.dim
      · exact ⟨Sum.inl (), (WedgeSum.incl_eq_base_iff.mpr hz).symm⟩
      · obtain ⟨y, rfl⟩ := exists_ballCollapse_eq hz
        exact ⟨Sum.inr ⟨x, y⟩, rfl⟩
  · rintro ⟨x, a⟩ ⟨y, b⟩ ha hb h
    have ha' : (a : Fin x.1.dim → ℝ) ∈ ball 0 1 := hopen ⟨x, a⟩ fun h => ha ((hBr _).mpr h)
    have hb' : (b : Fin y.1.dim → ℝ) ∈ ball 0 1 := hopen ⟨y, b⟩ fun h => hb ((hBr _).mpr h)
    have h : map x.1.dim x.1.cell a = map y.1.dim y.1.cell b := congrArg Subtype.val h
    obtain rfl : x = y := by
      by_contra hxy
      exact (CellPoset.disjoint_openCell fun e => hxy (Subtype.ext e)).le_bot
        ⟨mem_image_of_mem _ ha', h ▸ mem_image_of_mem _ hb'⟩
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    exact (map x.1.dim x.1.cell).injOn (by rwa [source_eq]) (by rwa [source_eq]) h
  · rintro ⟨x, a⟩ ⟨y, b⟩ ha hb h
    rcases WedgeSum.incl_eq_incl_iff.mp h with ⟨h, -⟩ | h
    · exact (ha ((hBr _).mpr (ballCollapse_eq_basepoint_iff.mp h))).elim
    · obtain rfl : x = y := congrArg Sigma.fst h
      have h := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      rcases ballCollapse_injOn h with rfl | h
      · rfl
      · exact (ha ((hBr _).mpr h.1)).elim

namespace PosetMatching

/-- **Wedges of spheres.** Let `M` be an acyclic matching on the cells of a finite CW complex `C`
such that all matched pairs are regular. Suppose that there is a critical vertex `v` and that all
other critical cells have the same dimension `d`. Then `C` is homotopy equivalent to a wedge of
spheres of dimension `d`, one for each critical cell different from `v`. -/
theorem IsAcyclic.nonempty_homotopyEquiv_sphereWedge {X : Type u} [TopologicalSpace X] [T2Space X]
    {C : Set X} [CWComplex C] [RelCWComplex.Finite C] {M : PosetMatching (CellPoset C)}
    (hM : M.IsAcyclic) (hreg : ∀ a ∈ M.lower, CellPoset.IsRegularPair a (M.up a))
    {v : CellPoset C} (hv : v ∈ M.critical) (hv₀ : v.dim = 0) (d : ℕ)
    (hd : ∀ x ∈ M.critical, x ≠ v → x.dim = d) :
    Nonempty (C ≃ₕ TopCat.sphereWedge.{u} fun _ : {x // x ∈ M.critical ∧ x ≠ v} => d) := by
  obtain ⟨W, _, _, _, _, ⟨e⟩, hcell⟩ := hM.exists_cwComplex_homotopyEquiv hreg
  -- The cells of `W` correspond to the critical cells.
  let c := fun m => (hcell m).some
  let E : CellPoset (univ : Set W) ≃ {x // x ∈ M.critical} :=
    Equiv.ofBijective (fun y => ⟨(c y.dim y.cell).1, (c y.dim y.cell).2.1⟩) (by
      constructor
      · rintro ⟨n, y⟩ ⟨n', y'⟩ h
        have h : (c n y).1 = (c n' y').1 := congrArg Subtype.val h
        obtain rfl : n = n' := (c n y).2.2.symm.trans (h ▸ (c n' y').2.2)
        rw [(c n).injective (Subtype.ext h)]
      · rintro ⟨x, hx⟩
        exact ⟨⟨x.dim, (c x.dim).symm ⟨x, hx, rfl⟩⟩, Subtype.ext
          (congrArg (fun z : {z // z ∈ M.critical ∧ z.dim = x.dim} => z.1)
            ((c x.dim).apply_symm_apply ⟨x, hx, rfl⟩))⟩)
  have hE : ∀ y, (E y).1.dim = y.dim := fun y => (c y.dim y.cell).2.2
  let w := E.symm ⟨v, hv⟩
  have hw : E w = ⟨v, hv⟩ := E.apply_symm_apply _
  have hw₀ : w.dim = 0 := by rw [← hE, hw, hv₀]
  have hWd : ∀ y, y ≠ w → y.dim = d := fun y hy => by
    rw [← hE]
    exact hd _ (E y).2 fun h => hy (E.injective ((Subtype.ext h).trans hw.symm))
  obtain ⟨f⟩ := nonempty_homeomorph_sphereWedge hw₀ fun y p hp => by
    obtain h | ⟨z, hz⟩ := CellPoset.mem_iff.mp (cellFrontier_subset_complex _ _ hp)
    · exact h.elim
    · have hlt := CellPoset.dim_strictMono (CellPoset.lt_of_frontier ⟨p, hz, hp⟩)
      by_cases hzw : z = w
      · exact hzw ▸ hz
      · have hyw : y ≠ w := fun h => by simp [h, hw₀] at hlt
        exact absurd hlt (by simp [hWd z hzw, hWd y hyw])
  have hdim : (fun y : {y : CellPoset (univ : Set W) // y ≠ w} => y.1.dim) = fun _ => d :=
    funext fun y => hWd y.1 y.2
  rw [hdim] at f
  let σ : {y : CellPoset (univ : Set W) // y ≠ w} ≃ {x // x ∈ M.critical ∧ x ≠ v} :=
    (E.subtypeEquiv (q := fun x => x.1 ≠ v) fun y => not_congr
      ⟨fun h => h ▸ congrArg Subtype.val hw, fun h =>
        E.injective ((Subtype.ext h).trans hw.symm)⟩).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ M.critical) (· ≠ v))
  exact ⟨(e.trans (Homeomorph.Set.univ W).symm.toHomotopyEquiv).trans
    (f.trans (TopCat.sphereWedgeIndexHomeomorph σ d)).toHomotopyEquiv⟩

/-- **Wedges of spheres, for regular CW complexes.** Let `M` be an acyclic matching on the face
poset of a finite regular CW complex `X`, for instance of a polyhedral complex. If there is a
critical vertex `v` and all other critical faces have dimension `d`, then `X` is homotopy equivalent
to a wedge of spheres of dimension `d`, one for each critical face different from `v`. -/
theorem IsAcyclic.nonempty_homotopyEquiv_sphereWedge_of_facePoset {X : Type u} [TopologicalSpace X]
    [T2Space X] [CWComplex (univ : Set X)] [CW.IsRegularCW (univ : Set X)]
    [RelCWComplex.Finite (univ : Set X)] {M : PosetMatching (CW.FacePoset X)} (hM : M.IsAcyclic)
    {v : CW.FacePoset X} (hv : v ∈ M.critical) (hv₀ : v.dim = 0) (d : ℕ)
    (hd : ∀ F ∈ M.critical, F ≠ v → F.dim = d) :
    Nonempty (X ≃ₕ TopCat.sphereWedge.{u} fun _ : {F // F ∈ M.critical ∧ F ≠ v} => d) := by
  let e := CellPoset.facePosetEquiv X
  have hdim : ∀ F, (e.symm F).dim = F.dim := fun F => by
    rw [← CellPoset.dim_facePosetEquiv]
    exact congrArg CW.FacePoset.dim (e.apply_symm_apply F)
  have hcrit : ∀ x, x ∈ (M.comap e.toOrderEmbedding).critical ↔ e x ∈ M.critical := fun x =>
    mem_critical_comap_orderIso e
  obtain ⟨f⟩ := (hM.comap e.toOrderEmbedding).nonempty_homotopyEquiv_sphereWedge
    (fun a ha => CellPoset.isRegularPair_of_isRegularCW (covBy_up _ ha)) (v := e.symm v)
    ((hcrit _).mpr (by rwa [e.apply_symm_apply])) ((hdim v).trans hv₀) d fun x hx hxv => by
      have h := hd (e x) ((hcrit x).mp hx) fun h => hxv (h ▸ (e.symm_apply_apply x).symm)
      rwa [← hdim, e.symm_apply_apply] at h
  let σ : {x // x ∈ (M.comap e.toOrderEmbedding).critical ∧ x ≠ e.symm v} ≃
      {F // F ∈ M.critical ∧ F ≠ v} :=
    e.toEquiv.subtypeEquiv fun x => and_congr (hcrit x) (not_congr e.eq_symm_apply)
  exact ⟨((Homeomorph.Set.univ X).symm.toHomotopyEquiv.trans f).trans
    (TopCat.sphereWedgeIndexHomeomorph σ d).toHomotopyEquiv⟩

open TauCeti.SetLike AbstractSimplicialComplex in
/-- **Wedges of spheres, for simplicial complexes.** Let `M` be an acyclic matching on the nonempty
faces of a finite simplicial complex `K`. If there is a critical vertex `v` and all other critical
faces have dimension `d`, that is, `d + 1` vertices, then the realization of `K` is homotopy
equivalent to a wedge of spheres of dimension `d`, one for each critical face different from `v`. -/
theorem IsAcyclic.nonempty_homotopyEquiv_sphereWedge_poly {ι : Type u}
    {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) {M : PosetMatching (Face K)}
    (hM : M.IsAcyclic) {v : Face K} (hv : v ∈ M.critical) (hv₀ : v.1.card = 1) (d : ℕ)
    (hd : ∀ σ ∈ M.critical, σ ≠ v → σ.1.card = d + 1) :
    Nonempty (Nerve.Poly K ≃ₕ
      TopCat.sphereWedge.{u} fun _ : {σ // σ ∈ M.critical ∧ σ ≠ v} => d) := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let _ := realizationCWComplex (⊤ : AbstractSimplicialComplex ι)
  let e := CellPoset.polyFaceEquiv (PreAbstractSimplicialComplex.le_top K)
  have := CellPoset.isRegularCW_polySubcomplex ⊤ K
  have : _root_.Finite (Face K) := hK.to_subtype
  have : RelCWComplex.Finite
      (CellPoset.polySubcomplex ⊤ K : Set (⊤ : AbstractSimplicialComplex ι).Realization) :=
    finite_of_finite_cells (.of_equiv _ (e.toEquiv.trans CellPoset.sigmaEquiv))
  have hcrit : ∀ x, x ∈ (M.comap e.symm.toOrderEmbedding).critical ↔ e.symm x ∈ M.critical :=
    fun x => mem_critical_comap_orderIso e.symm
  have hcrit' : ∀ σ, e σ ∈ (M.comap e.symm.toOrderEmbedding).critical ↔ σ ∈ M.critical :=
    fun σ => by rw [hcrit, e.symm_apply_apply]
  obtain ⟨f⟩ := (hM.comap e.symm.toOrderEmbedding).nonempty_homotopyEquiv_sphereWedge
    (fun a ha => CellPoset.isRegularPair_of_isRegularCW (covBy_up _ ha)) (v := e v)
    ((hcrit' v).mpr hv) (by rw [CellPoset.dim_polyFaceEquiv, hv₀]) d fun x hx hxv => by
      obtain ⟨σ, rfl⟩ := e.surjective x
      rw [CellPoset.dim_polyFaceEquiv, hd σ ((hcrit' σ).mp hx) fun h => hxv (h ▸ rfl)]
      rfl
  let σ : {σ // σ ∈ M.critical ∧ σ ≠ v} ≃
      {x // x ∈ (M.comap e.symm.toOrderEmbedding).critical ∧ x ≠ e v} :=
    e.toEquiv.subtypeEquiv fun σ => and_congr (hcrit' σ).symm (not_congr e.injective.eq_iff.symm)
  exact ⟨((Homeomorph.setCongr (CellPoset.coe_polySubcomplex ⊤ K)).symm.toHomotopyEquiv.trans
    f).trans (TopCat.sphereWedgeIndexHomeomorph σ d).symm.toHomotopyEquiv⟩

end PosetMatching

/-- A wedge of one sphere is homeomorphic to this sphere. -/
theorem nonempty_homeomorph_sphereWedge_of_unique (J : Type u) [Unique J] (d : ℕ) :
    Nonempty (TopCat.sphere.{u} d ≃ₜ TopCat.sphereWedge.{u} fun _ : J => d) := by
  have := TopCat.t2Space_sphereWedge.{u} fun _ : J => d
  have : CompactSpace (TopCat.sphere.{u} d) := (Homeomorph.ulift.{u, 0}
    (X := sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)).symm.compactSpace
  let f : C(TopCat.sphere.{u} d, TopCat.sphereWedge.{u} fun _ : J => d) :=
    WedgeSum.incl (fun _ : J => TopCat.sphereBasepoint.{u} d) default
  have hf : Function.Bijective f := by
    refine ⟨WedgeSum.incl_injective _, fun z => ?_⟩
    induction z using WedgeSum.ind with
    | base => exact ⟨_, WedgeSum.incl_apply_self _⟩
    | incl j y =>
      obtain rfl := Unique.eq_default j
      exact ⟨y, rfl⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) f.continuous⟩

/-- A wedge of spheres of the same dimension that are indexed by a finite set is the wedge
`TopCat.sphereBouquet k d`, where `k` is the number of spheres. -/
theorem nonempty_homeomorph_sphereBouquet (J : Type) [_root_.Finite J] (d : ℕ) :
    Nonempty (TopCat.sphereWedge.{0} (fun _ : J => d) ≃ₜ TopCat.sphereBouquet (Nat.card J) d) := by
  rw [TopCat.sphereBouquet_def]
  exact ⟨TopCat.sphereWedgeIndexHomeomorph (Finite.equivFin J) d⟩

end TopComb
