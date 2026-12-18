module

public import MetricReconstruction.Stability
public import TopComb.Simplicial.VertexComponents
public import TauCeti.AlgebraicTopology.Singular.BettiNumber

import TauCeti.AlgebraicTopology.Singular.Reduced

@[expose] public section

/-!
# Degree-zero persistence of finite Rips metric thickenings

The zeroth Betti number at each radius is the number of components of the Rips graph.
All vertices are present at radius zero, so the positive finite bars are determined by the
successive radii at which the number of components decreases. A small-distortion correspondence
gives surjections of components in both directions after increasing the radius. The resulting
inequalities match the finite death times in decreasing order and bound the lengths of any
remaining intervals.
-/

noncomputable section

open CategoryTheory Metric Set TopComb TopComb.VertexComponents
open scoped NNReal ENNReal

universe u v

namespace MetricReconstruction

variable (X : Type u) [MetricSpace X]

/-- The components of the closed Rips graph at radius `r`. -/
abbrev RipsComponents (r : ℝ≥0) :=
  @VertexComponents.Components X (Classical.decEq X) (vietorisRipsLeFiltration X r)

/-- The number of components of the closed Rips graph at radius `r`. -/
def ripsComponentCount (r : ℝ≥0) : ℕ := Nat.card (RipsComponents X r)

/-- A pair is a face of the closed Rips complex exactly when its distance is at most the scale. -/
theorem pair_mem_rips_iff {r : ℝ≥0} {x y : X} :
    letI := Classical.decEq X
    ({x, y} : Finset X) ∈ vietorisRipsLeFiltration X r ↔ nndist x y ≤ r := by
  classical
  change ({x,y} : Finset X) ∈ vietorisRipsLeComplex X r.coe_nonneg ↔ _
  rw [mem_vietorisRipsLeComplex]
  constructor
  · intro h
    exact h.2 x (by simp) y (by simp)
  · intro h
    refine ⟨by simp, ?_⟩
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp
    · exact h
    · rw [dist_comm]
      exact h
    · simp

/-- A vertex map that shifts edge distances by at most `δ` acts on Rips components. -/
def ripsComponentsMap {Y : Type v} [MetricSpace Y] (f : X → Y) {r δ : ℝ≥0}
    (hf : ∀ x y, nndist x y ≤ r → nndist (f x) (f y) ≤ r + δ) :
    RipsComponents X r → RipsComponents Y (r + δ) := by
  exact Quot.lift (fun x => Quot.mk _ (f x)) (fun x y h =>
    Quot.sound ((pair_mem_rips_iff Y).2 (hf x y ((pair_mem_rips_iff X).1 h))))

private instance [Finite X] {r : ℝ≥0} : Finite (RipsComponents X r) :=
  inferInstanceAs (Finite (Quot _))

/-- Increasing the radius does not increase the number of components if the source has finitely
many components. -/
theorem ripsComponentCount_le_of_le {r s : ℝ≥0} (hrs : r ≤ s) [Finite (RipsComponents X r)] :
    ripsComponentCount X s ≤ ripsComponentCount X r := by
  have hs : r + (s - r) = s := add_tsub_cancel_of_le hrs
  let f := ripsComponentsMap X id (r := r) (δ := s - r)
    (fun _ _ h => hs.symm ▸ (h.trans hrs))
  rw [← hs]
  apply Nat.card_le_card_of_surjective f
  intro y
  induction y using Quot.ind with
  | _ y => exact ⟨Quot.mk _ y, rfl⟩

/-- The number of Rips components is nonincreasing in the radius. -/
theorem antitone_ripsComponentCount [Finite X] : Antitone (ripsComponentCount X) :=
  fun _ _ hrs => ripsComponentCount_le_of_le X hrs

/-- At radius zero the Rips graph has one component per vertex. -/
theorem ripsComponentCount_zero : ripsComponentCount X 0 = Nat.card X := by
  let e : RipsComponents X 0 ≃ X :=
    { toFun := Quot.lift id (fun x y h =>
        nndist_eq_zero.mp (le_antisymm ((pair_mem_rips_iff X).1 h) zero_le))
      invFun := Quot.mk _
      left_inv := fun p => by
        obtain ⟨x, rfl⟩ := Quot.exists_rep p
        rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

/-- The number of Rips components equals the zeroth Betti number of the thickening. -/
theorem ripsComponentCount_eq_bettiNumber [Finite X] (k : Type u) [Field k] (r : ℝ≥0) :
    ripsComponentCount X r =
      TauCeti.bettiNumber k (ComplexThickening (vietorisRipsLe X (r : ℝ))) 0 := by
  classical
  rw [TauCeti.bettiNumber_zero]
  let K := vietorisRipsLeFiltration X r
  let e := ComplexThickening.realizationHomeomorph K
  let e' : ZerothHomotopy K.Realization ≃ ZerothHomotopy
      (ComplexThickening (vietorisRipsLe X (r : ℝ))) :=
    { toFun := ZerothHomotopy.lift (ZerothHomotopy.mk ∘ e)
        (fun {_ _} p => ZerothHomotopy.sound (Path.map p e.continuous))
      invFun := ZerothHomotopy.lift (ZerothHomotopy.mk ∘ e.symm)
        (fun {_ _} p => ZerothHomotopy.sound (Path.map p e.symm.continuous))
      left_inv := fun p => by
        induction p using ZerothHomotopy.rec with
        | mk x => exact congrArg ZerothHomotopy.mk (e.symm_apply_apply x)
      right_inv := fun p => by
        induction p using ZerothHomotopy.rec with
        | mk x => exact congrArg ZerothHomotopy.mk (e.apply_symm_apply x) }
  exact Nat.card_congr ((VertexComponents.realizationEquiv K).trans e')

/-- Every transition map of degree-zero persistent homology for a finite Rips thickening
is surjective. Each component at the target radius contains a vertex, which is already
present at every earlier radius. -/
theorem epi_ripsDegreeZero_map [Finite X] (k : Type u) [Field k] {r s : ℝ≥0} (hrs : r ≤ s) :
    Epi ((thickeningFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
      (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)).map
        (homOfLE hrs)) := by
  classical
  let K : ℝ≥0 → AbstractSimplicialComplex X := vietorisRipsLeFiltration X
  have hK : Monotone K := monotone_vietorisRipsLeFiltration X
  let R := ModuleCat.of.{u} k k
  let H := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) 0).obj R
  let f := (realizationFunctor K hK).map (homOfLE hrs)
  have hf : Epi (H.map f) := by
    constructor
    intro Z g h hgh
    apply TauCeti.singularHomology₀_hom_ext R
    intro z
    let v := supportVertex (K s) z
    have hz := joined_vertex (K s) (mem_star (K s) z)
    rw [TauCeti.singularHomology₀Section_eq_of_joined R hz]
    have hv : f ((K r).vertex v) = (K s).vertex v := by
      apply Subtype.ext
      change (AbstractSimplicialComplex.realizationMap (hK hrs) ((K r).vertex v)).1 =
        ((K s).vertex v).1
      rw [AbstractSimplicialComplex.realizationMap_val,
        AbstractSimplicialComplex.vertex_val, AbstractSimplicialComplex.vertex_val]
    have hh := congrArg (fun m => TauCeti.singularHomology₀Section R ((K r).vertex v) ≫ m) hgh
    have hn : TauCeti.singularHomology₀Section R ((K r).vertex v) ≫ H.map f =
        TauCeti.singularHomology₀Section R (f ((K r).vertex v)) :=
      TauCeti.singularHomology₀Section_naturality R f ((K r).vertex v)
    rw [← Category.assoc, ← Category.assoc, hn, hv] at hh
    exact hh
  let e := persistentHomologyIso K hK (ModuleCat k) R 0
  have he : Epi (e.hom.app r ≫ (thickeningFunctor K hK ⋙ H).map (homOfLE hrs)) := by
    rw [← e.hom.naturality]
    change Epi (H.map f ≫ e.hom.app s)
    infer_instance
  exact epi_of_epi (e.hom.app r) ((thickeningFunctor K hK ⋙ H).map (homOfLE hrs))

/-- A correspondence of distortion at most `δ` bounds the shifted component counts whenever
the original counts are finite. -/
theorem ripsComponentCount_le_of_edistortion_le_of_finiteComponents {Y : Type v} [MetricSpace Y]
    {S : Set (X × Y)} (hS : IsCorrespondence S)
    {δ : ℝ≥0} (hδ : edistortion S ≤ (δ : ℝ≥0∞)) (r : ℝ≥0)
    [Finite (RipsComponents X r)] [Finite (RipsComponents Y r)] :
    ripsComponentCount X (r + δ) ≤ ripsComponentCount Y r ∧
      ripsComponentCount Y (r + δ) ≤ ripsComponentCount X r := by
  have hb {x x' : X} {y y' : Y} (h₁ : (x,y) ∈ S) (h₂ : (x',y') ∈ S) :
      |dist x x' - dist y y'| ≤ (δ : ℝ) := by
    apply (ENNReal.ofReal_le_ofReal_iff δ.coe_nonneg).mp
    rw [← ENNReal.coe_nnreal_eq, ← Real.dist_eq, ← edist_dist]
    exact (edist_dist_le_edistortion h₁ h₂).trans hδ
  choose f hf using hS.exists_right
  choose g hg using hS.exists_left
  let f' := ripsComponentsMap X f (r := r) (δ := δ) (fun x y h => by
    change dist (f x) (f y) ≤ (r : ℝ) + δ
    have h' : dist x y ≤ (r : ℝ) := h
    linarith [(abs_le.mp (hb (hf x) (hf y))).1])
  let g' := ripsComponentsMap Y g (r := r) (δ := δ) (fun x y h => by
    change dist (g x) (g y) ≤ (r : ℝ) + δ
    have h' : dist x y ≤ (r : ℝ) := h
    linarith [(abs_le.mp (hb (hg x) (hg y))).2])
  constructor
  · apply Nat.card_le_card_of_surjective g'
    intro x
    induction x using Quot.ind with
    | _ x =>
      refine ⟨Quot.mk _ (f x), Quot.sound ((pair_mem_rips_iff X).2 ?_)⟩
      have h := (abs_le.mp (hb (hg (f x)) (hf x))).2
      rw [dist_self, sub_zero] at h
      exact (show nndist (g (f x)) x ≤ δ from h).trans (le_add_of_nonneg_left zero_le)
  · apply Nat.card_le_card_of_surjective f'
    intro y
    induction y using Quot.ind with
    | _ y =>
      refine ⟨Quot.mk _ (g y), Quot.sound ((pair_mem_rips_iff Y).2 ?_)⟩
      have h := (abs_le.mp (hb (hf (g y)) (hg y))).1
      simp only [dist_self, zero_sub, neg_le_neg_iff] at h
      exact (show nndist (f (g y)) y ≤ δ from h).trans (le_add_of_nonneg_left zero_le)

/-- A correspondence of distortion at most `δ` gives surjections of Rips components in both
directions after increasing the radius by `δ`. -/
theorem ripsComponentCount_le_of_edistortion_le {Y : Type v} [MetricSpace Y]
    [Finite X] [Finite Y] {S : Set (X × Y)} (hS : IsCorrespondence S)
    {δ : ℝ≥0} (hδ : edistortion S ≤ (δ : ℝ≥0∞)) (r : ℝ≥0) :
    ripsComponentCount X (r + δ) ≤ ripsComponentCount Y r ∧
      ripsComponentCount Y (r + δ) ≤ ripsComponentCount X r :=
  ripsComponentCount_le_of_edistortion_le_of_finiteComponents X hS hδ r

section DeathTimes

variable [Finite X]

private def criticalScales : Finset ℝ≥0 :=
  letI := Fintype.ofFinite (X × X)
  insert 0 ((Finset.univ : Finset (X × X)).image fun p => nndist p.1 p.2)

private theorem zero_mem_criticalScales : 0 ∈ criticalScales X := by
  unfold criticalScales
  exact Finset.mem_insert_self ..

private theorem nndist_mem_criticalScales (x y : X) : nndist x y ∈ criticalScales X := by
  let := Fintype.ofFinite (X × X)
  unfold criticalScales
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(x,y), Finset.mem_univ _, rfl⟩)

private theorem exists_criticalScale_le (r : ℝ≥0) :
    ∃ s ∈ criticalScales X, s ≤ r ∧ ripsComponentCount X s = ripsComponentCount X r := by
  classical
  let D := (criticalScales X).filter (· ≤ r)
  have hD : D.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨zero_mem_criticalScales X, zero_le⟩⟩
  let s := D.max' hD
  have hs := Finset.mem_filter.mp (Finset.max'_mem D hD)
  refine ⟨s, hs.1, hs.2, ?_⟩
  have hK : vietorisRipsLeFiltration X s = vietorisRipsLeFiltration X r := by
    apply AbstractSimplicialComplex.ext
    ext σ
    change σ ∈ vietorisRipsLeComplex X s.coe_nonneg ↔
      σ ∈ vietorisRipsLeComplex X r.coe_nonneg
    simp only [mem_vietorisRipsLeComplex, mem_vietorisRipsLe]
    constructor
    · intro h
      exact ⟨h.1, fun x hx y hy => (h.2 x hx y hy).trans hs.2⟩
    · intro h
      exact ⟨h.1, fun x hx y hy =>
        Finset.le_max' D (nndist x y)
          (Finset.mem_filter.mpr ⟨nndist_mem_criticalScales X x y, h.2 x hx y hy⟩)⟩
  unfold ripsComponentCount
  exact congrArg (fun K => Nat.card (@VertexComponents.Components X (Classical.decEq X) K)) hK

private theorem exists_criticalScale_count_le_one [Nonempty X] :
    ∃ s ∈ criticalScales X, ripsComponentCount X s ≤ 1 := by
  classical
  let D := criticalScales X
  have hD : D.Nonempty := ⟨0, zero_mem_criticalScales X⟩
  let s := D.max' hD
  refine ⟨s, Finset.max'_mem D hD, ?_⟩
  let x : X := Classical.arbitrary X
  let : Nonempty (RipsComponents X s) := ⟨Quot.mk _ x⟩
  let : Subsingleton (RipsComponents X s) := ⟨fun a b => by
    obtain ⟨v, rfl⟩ := Quot.exists_rep a
    obtain ⟨w, rfl⟩ := Quot.exists_rep b
    exact Quot.sound ((pair_mem_rips_iff X).2
      (Finset.le_max' D _ (nndist_mem_criticalScales X v w)))⟩
  exact Nat.card_unique.le

/-- The `i`-th largest finite death time in degree zero, padded by zero after the last bar.
The index starts at zero and the surviving essential component is excluded. -/
def ripsDeathTime (i : ℕ) : ℝ≥0 :=
  sInf {r | ripsComponentCount X r ≤ i + 1}

/-- The death time has passed precisely when the number of components is at most `i + 1`. -/
theorem ripsDeathTime_le_iff [Nonempty X] (i : ℕ) (r : ℝ≥0) :
    ripsDeathTime X i ≤ r ↔ ripsComponentCount X r ≤ i + 1 := by
  classical
  let D := (criticalScales X).filter fun r => ripsComponentCount X r ≤ i + 1
  obtain ⟨b,hb₁,hb₂⟩ := exists_criticalScale_count_le_one X
  have hD : D.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb₁, hb₂.trans (by omega)⟩⟩
  let d := D.min' hD
  have hd := (Finset.mem_filter.mp (Finset.min'_mem D hD)).2
  have hleast : IsLeast {r | ripsComponentCount X r ≤ i + 1} d := by
    refine ⟨hd, ?_⟩
    intro r hr
    obtain ⟨s, hs, hsr, hcount⟩ := exists_criticalScale_le X r
    apply (Finset.min'_le D s ?_).trans hsr
    exact Finset.mem_filter.mpr ⟨hs, hcount ▸ hr⟩
  rw [ripsDeathTime, hleast.csInf_eq]
  exact ⟨fun h => (antitone_ripsComponentCount X h).trans hd, fun hr => hleast.2 hr⟩

/-- The finite bars are listed in decreasing order of death time. -/
theorem antitone_ripsDeathTime [Nonempty X] : Antitone (ripsDeathTime X) := by
  intro i j hij
  apply (ripsDeathTime_le_iff X j _).mpr
  exact ((ripsDeathTime_le_iff X i _).mp le_rfl).trans (Nat.add_le_add_right hij 1)

/-- The padding time is zero exactly when there is no finite bar at that index. -/
theorem ripsDeathTime_eq_zero_iff [Nonempty X] (i : ℕ) :
    ripsDeathTime X i = 0 ↔ Nat.card X ≤ i + 1 := by
  rw [← le_zero_iff, ripsDeathTime_le_iff, ripsComponentCount_zero]

/-- The finite intervals alive at radius `r`, together with the essential interval, count
the zeroth Betti number of the closed Rips thickening. -/
theorem ripsDegreeZero_alive_card [Nonempty X] (k : Type u) [Field k] (r : ℝ≥0) :
    Nat.card {i : Fin (Nat.card X - 1) // r < ripsDeathTime X i} + 1 =
      TauCeti.bettiNumber k (ComplexThickening (vietorisRipsLe X (r : ℝ))) 0 := by
  have hmax : ripsComponentCount X r ≤ Nat.card X := by
    rw [← ripsComponentCount_zero X]
    exact antitone_ripsComponentCount X zero_le
  have : Nonempty (RipsComponents X r) := ⟨Quot.mk _ (Classical.arbitrary X)⟩
  have hpos : 0 < ripsComponentCount X r := Nat.card_pos
  have h (i : ℕ) : r < ripsDeathTime X i ↔ i < ripsComponentCount X r - 1 := by
    rw [← not_le, ripsDeathTime_le_iff, not_le]
    omega
  let e : {i : Fin (Nat.card X - 1) // r < ripsDeathTime X i} ≃
      Fin (ripsComponentCount X r - 1) :=
    { toFun := fun i => ⟨i.1, (h i.1).mp i.2⟩
      invFun := fun i => ⟨⟨i, by omega⟩, (h i).mpr i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← ripsComponentCount_eq_bettiNumber, Nat.card_congr e, Nat.card_fin]
  omega

end DeathTimes

section Matching

variable (Y : Type v) [MetricSpace Y]

/-- The finite degree-zero bars of a finite metric space, indexed by decreasing death time.
Their birth times are all zero. -/
abbrev RipsDegreeZeroBars (X : Type*) := Fin (Nat.card X - 1)

/-- A partial matching of finite degree-zero Rips bars with bottleneck cost at most `δ`.
The essential bars of the two nonempty spaces are paired with each other. All birth times
are zero, so the cost is the distance of the death times, or half the death time of an
unmatched bar. -/
structure RipsDegreeZeroMatching (δ : ℝ≥0) where
  left : Set (RipsDegreeZeroBars X)
  right : Set (RipsDegreeZeroBars Y)
  pairs : left ≃ right
  cost (i : left) :
    dist (ripsDeathTime X i.1) (ripsDeathTime Y (pairs i).1) ≤ (δ : ℝ)
  leftDiagonal (i : RipsDegreeZeroBars X) (hi : i ∉ left) :
    ripsDeathTime X i ≤ δ + δ
  rightDiagonal (i : RipsDegreeZeroBars Y) (hi : i ∉ right) :
    ripsDeathTime Y i ≤ δ + δ

/-- The bottleneck distance between the degree-zero persistence diagrams of the closed Rips
filtrations of two finite nonempty metric spaces. Only the finite bars enter the partial
matching because the two essential intervals agree. -/
def ripsDegreeZeroBottleneckDistance [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    ℝ≥0∞ :=
  ⨅ (δ : ℝ≥0) (_ : Nonempty (RipsDegreeZeroMatching X Y δ)), (δ : ℝ≥0∞)

variable {X Y} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]

/-- A correspondence of distortion at most `δ` bounds the difference between the ordered
death times in the degree-zero Rips persistence diagrams. -/
theorem dist_ripsDeathTime_le_of_edistortion_le {S : Set (X × Y)} (hS : IsCorrespondence S)
    {δ : ℝ≥0} (hδ : edistortion S ≤ (δ : ℝ≥0∞)) (i : ℕ) :
    dist (ripsDeathTime X i) (ripsDeathTime Y i) ≤ (δ : ℝ) := by
  have hX :=
    (ripsComponentCount_le_of_edistortion_le X hS hδ (ripsDeathTime Y i)).1
  have hY :=
    (ripsComponentCount_le_of_edistortion_le X hS hδ (ripsDeathTime X i)).2
  have hx : ripsDeathTime X i ≤ ripsDeathTime Y i + δ :=
    (ripsDeathTime_le_iff X i _).mpr
      (hX.trans ((ripsDeathTime_le_iff Y i _).mp le_rfl))
  have hy : ripsDeathTime Y i ≤ ripsDeathTime X i + δ :=
    (ripsDeathTime_le_iff Y i _).mpr
      (hY.trans ((ripsDeathTime_le_iff X i _).mp le_rfl))
  rw [NNReal.dist_eq, abs_le]
  have hx' : (ripsDeathTime X i : ℝ) ≤ (ripsDeathTime Y i : ℝ) + δ := hx
  have hy' : (ripsDeathTime Y i : ℝ) ≤ (ripsDeathTime X i : ℝ) + δ := hy
  exact ⟨by linarith, by linarith⟩

/-- A correspondence gives a partial matching of degree-zero bars at a cost at most its
distortion. Bars of the same index are paired when both spaces have that index, and any
remaining bar has death time at most the distortion. -/
theorem nonempty_ripsDegreeZeroMatching_of_edistortion_le
    {S : Set (X × Y)} (hS : IsCorrespondence S)
    {δ : ℝ≥0} (hδ : edistortion S ≤ (δ : ℝ≥0∞)) :
    Nonempty (RipsDegreeZeroMatching X Y δ) := by
  let L : Set (RipsDegreeZeroBars X) := {i | i.1 < Nat.card Y - 1}
  let R : Set (RipsDegreeZeroBars Y) := {i | i.1 < Nat.card X - 1}
  let e : L ≃ R :=
    { toFun := fun i => ⟨⟨i.1, i.2⟩, i.1.2⟩
      invFun := fun i => ⟨⟨i.1, i.2⟩, i.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨⟨L, R, e, fun i => dist_ripsDeathTime_le_of_edistortion_le hS hδ i.1,
    fun i hi => ?_, fun i hi => ?_⟩⟩
  · have h := dist_ripsDeathTime_le_of_edistortion_le hS hδ i.1
    have hz : ripsDeathTime Y i.1 = 0 := by
      apply (ripsDeathTime_eq_zero_iff Y i.1).mpr
      change ¬ i.1 < Nat.card Y - 1 at hi
      omega
    rw [hz, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
      abs_of_nonneg (ripsDeathTime X i.1).coe_nonneg] at h
    exact (NNReal.coe_le_coe.mp h).trans (le_add_of_nonneg_right zero_le)
  · have h := dist_ripsDeathTime_le_of_edistortion_le hS hδ i.1
    have hz : ripsDeathTime X i.1 = 0 := by
      apply (ripsDeathTime_eq_zero_iff X i.1).mpr
      change ¬ i.1 < Nat.card X - 1 at hi
      omega
    rw [dist_comm, hz, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
      abs_of_nonneg (ripsDeathTime Y i.1).coe_nonneg] at h
    exact (NNReal.coe_le_coe.mp h).trans (le_add_of_nonneg_right zero_le)

/-- The degree-zero case of Corollary 6.13 of arXiv:1706.04876 for finite nonempty spaces
with closed Rips metric thickenings. The bottleneck distance is at most twice the
correspondence Gromov–Hausdorff distance. -/
theorem corollary_6_13_degreeZero :
    ripsDegreeZeroBottleneckDistance X Y ≤ 2 * correspondenceEGHDist X Y := by
  by_contra! h
  obtain ⟨a, ha, ha'⟩ := exists_between h
  have ha₀ : a ≠ ⊤ := ha'.ne_top
  have hδ : 2 * correspondenceEGHDist X Y < (a.toNNReal : ℝ≥0∞) := by
    rwa [ENNReal.coe_toNNReal ha₀]
  have hinf : (⨅ (S : Set (X × Y)) (_ : IsCorrespondence S), edistortion S) <
      (a.toNNReal : ℝ≥0∞) := by
    rwa [correspondenceEGHDist_def, mul_comm,
      ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top] at hδ
  rw [iInf_lt_iff] at hinf
  obtain ⟨S, hS⟩ := hinf
  rw [iInf_lt_iff] at hS
  obtain ⟨hc, hd⟩ := hS
  have hM := nonempty_ripsDegreeZeroMatching_of_edistortion_le hc hd.le
  have hle : ripsDegreeZeroBottleneckDistance X Y ≤ (a.toNNReal : ℝ≥0∞) :=
    iInf_le_of_le a.toNNReal (iInf_le_of_le hM le_rfl)
  exact (not_le_of_gt ha') (hle.trans (ENNReal.coe_toNNReal ha₀).le)

end Matching

end MetricReconstruction
