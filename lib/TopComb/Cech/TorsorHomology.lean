module

public import TopComb.Cech.LoopHomology
public import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Basic

@[expose] public section

/-!
# Principal bundles with prescribed monodromy on the first homology group

* `TopComb.Cech.exists_isTorsorData_of_homology`: on a path connected space `X` with small
  contractible loops every homomorphism `φ : H₁(X; ℤ) → A` is the monodromy of a principal bundle
  with the discrete group `A`.
* `TopComb.Cech.fg_HOneInt`: if `X` is also compact, then `H₁(X; ℤ)` is finitely
  generated. The bundle for the quotient of `H₁(X; ℤ)` by a suitable finitely generated subgroup has
  a section.
-/

noncomputable section

open Set Filter Topology Function
open scoped unitInterval
open TauCeti

namespace TopComb.Cech

variable {A : Type} [AddCommGroup A] {X : Type} [TopologicalSpace X]

/-- Homotopic loops have the same class. -/
theorem loopHomology_eq_of_homotopic {x : X} {γ γ' : Path x x} (h : γ.Homotopic γ') :
    loopHomology γ = loopHomology γ' := by
  obtain ⟨H⟩ := h
  exact loopHomology_eq_of_freeHomotopy ⟨fun p => H (p.2, p.1), by fun_prop⟩ (fun r => by simp) _ _
    (fun s => by simp) fun s => by simp

/-- The class of a loop `γ` at `x` does not change if it is conjugated by a path to `x`. -/
theorem loopHomology_conj {x y : X} (p : Path x y) (γ : Path y y) :
    loopHomology ((p.trans γ).trans p.symm) = loopHomology γ := by
  have h1 := HurewiczOne.pathChain_add_sub_trans_mem_boundaries₁ (X := TopCat.of X) p γ
  have h2 := HurewiczOne.pathChain_add_sub_trans_mem_boundaries₁ (X := TopCat.of X)
    (p.trans γ) p.symm
  have h3 := HurewiczOne.pathChain_add_sub_trans_mem_boundaries₁ (X := TopCat.of X) p p.symm
  have h4 := HurewiczOne.pathChain_sub_mem_boundaries₁_of_homotopy (X := TopCat.of X)
    (Path.Homotopy.reflTransSymm p)
  have h5 := HurewiczOne.pathChain_const_mem_boundaries₁ (X := TopCat.of X) x
  refine congrArg _ ((HurewiczOne.loopClass_eq_iff (X := TopCat.of X) _ _).2 ?_)
  convert sub_mem (add_mem h3 h5) (add_mem (add_mem h1 h2) h4) using 1
  simp only [Path.refl]
  abel

section PathClass

variable [PathConnectedSpace X]

/-- **The class of a path** in the first homology group: it is closed by paths from a base point. -/
def pathClass {a b : X} (α : Path a b) : HOneInt X :=
  loopHomology (((PathConnectedSpace.somePath (Classical.arbitrary X) a).trans α).trans
    (PathConnectedSpace.somePath (Classical.arbitrary X) b).symm)

theorem pathClass_eq_of_homotopic {a b : X} {α β : Path a b} (h : α.Homotopic β) :
    pathClass α = pathClass β :=
  loopHomology_eq_of_homotopic (((Path.Homotopic.refl _).hcomp h).hcomp (Path.Homotopic.refl _))

theorem pathClass_trans {a b c : X} (α : Path a b) (β : Path b c) :
    pathClass (α.trans β) = pathClass α + pathClass β := by
  rw [pathClass, pathClass, pathClass, ← loopHomology_trans]
  refine loopHomology_eq_of_homotopic (Path.Homotopic.Quotient.eq.1 ?_)
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm _)]
  simp

theorem pathClass_cast {a b a' b' : X} (α : Path a b) (ha : a' = a) (hb : b' = b) :
    pathClass (α.cast ha hb) = pathClass α := by
  subst ha hb
  rfl

theorem pathClass_loop {a : X} (γ : Path a a) : pathClass γ = loopHomology γ :=
  loopHomology_conj _ γ

variable [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]

/-- Locally, the class of a path is the difference of the values of a function at its ends. -/
theorem exists_pathClass_eq_sub (x : X) : ∃ (V : Set X) (u : X → HOneInt X), IsOpen V ∧ x ∈ V ∧
    ∀ (y z : X) (α : Path y z), (∀ s, α s ∈ V) → pathClass α = u z - u y := by
  classical
  obtain ⟨U, hU, h⟩ := semilocallySimplyConnectedAt_def.1
    (SemilocallySimplyConnectedSpace.semilocallySimplyConnectedAt x)
  obtain ⟨V, ⟨hVo, hxV, hVc⟩, hVU⟩ := (isOpen_isPathConnected_basis x).mem_iff.1 hU
  let u : X → HOneInt X := fun z => if hz : z ∈ V then pathClass (hVc.joinedIn x hxV z hz).somePath
    else 0
  refine ⟨V, u, hVo, hxV, fun y z α hα => ?_⟩
  have hy : y ∈ V := by simpa using hα 0
  have hz : z ∈ V := by simpa using hα 1
  have h1 := pathClass_eq_of_homotopic (h (((hVc.joinedIn x hxV y hy).somePath.trans α).trans
    (hVc.joinedIn x hxV z hz).somePath.symm) ?_)
  · have h2 : ∀ {a b : X} (β : Path a b), pathClass β.symm = -pathClass β := fun {a b} β => by
      have h3 := pathClass_eq_of_homotopic (⟨(Path.Homotopy.reflTransSymm β)⟩ :
        Path.Homotopic (Path.refl a) (β.trans β.symm))
      have h4 := pathClass_trans (Path.refl a) (Path.refl a)
      rw [Path.refl_trans_refl, left_eq_add] at h4
      rw [pathClass_trans, h4] at h3
      exact (neg_eq_of_add_eq_zero_right h3.symm).symm
    have h4 := pathClass_trans (Path.refl x) (Path.refl x)
    rw [Path.refl_trans_refl, left_eq_add] at h4
    rw [pathClass_trans, pathClass_trans, h2, h4] at h1
    simp only [u, dite_eq_left hy, dite_eq_left hz]
    rw [← sub_eq_zero, ← h1]
    abel
  · rw [Path.trans_range, Path.trans_range, Path.symm_range]
    refine union_subset (union_subset ?_ ?_) ?_ <;> refine Subset.trans ?_ hVU <;>
      rintro _ ⟨s, rfl⟩
    exacts [(hVc.joinedIn x hxV y hy).somePath_mem s, hα s,
      (hVc.joinedIn x hxV z hz).somePath_mem s]

omit [SemilocallySimplyConnectedSpace X] in
/-- Two local functions as in `exists_pathClass_eq_sub` differ by a locally constant function. -/
theorem eventually_sub_eq_of_pathClass {V V' : Set X} {u u' : X → HOneInt X} (hV : IsOpen V)
    (hV' : IsOpen V')
    (h : ∀ (y z : X) (α : Path y z), (∀ s, α s ∈ V) → pathClass α = u z - u y)
    (h' : ∀ (y z : X) (α : Path y z), (∀ s, α s ∈ V') → pathClass α = u' z - u' y) {y : X}
    (hy : y ∈ V) (hy' : y ∈ V') : ∀ᶠ z in 𝓝 y, u z - u' z = u y - u' y := by
  obtain ⟨W, ⟨hWo, hyW, hWc⟩, hW⟩ := (isOpen_isPathConnected_basis y).mem_iff.1
    ((hV.inter hV').mem_nhds ⟨hy, hy'⟩)
  filter_upwards [hWo.mem_nhds hyW] with z hz
  obtain ⟨α, hα⟩ := hWc.joinedIn y hyW z hz
  have h1 := (h y z α fun s => (hW (hα s)).1).symm.trans (h' y z α fun s => (hW (hα s)).2)
  rw [← sub_eq_zero] at h1 ⊢
  rw [← h1]
  abel

/-- **Principal bundles with prescribed monodromy**: every homomorphism `φ : H₁(X; ℤ) → A` is the
monodromy of a principal bundle over `X` with the discrete abelian group `A`. -/
theorem exists_isTorsorData_of_homology (φ : HOneInt X →+ A) : ∃ t : X → X → A,
    IsTorsorData univ t ∧ ∀ (x : X) (γ : Path x x), monodromy t γ = φ (loopHomology γ) := by
  choose V u hVo hxV hu using exists_pathClass_eq_sub (X := X)
  refine ⟨fun x y => -φ (u x y), fun x _ => ?_, fun x γ => ?_⟩
  · filter_upwards [(hVo x).mem_nhds (hxV x)] with y hy
    filter_upwards [eventually_sub_eq_of_pathClass (hVo x) (hVo y) (hu x) (hu y) hy (hxV y)]
      with z hz
    have := congrArg φ hz
    rw [map_sub, map_sub] at this
    rw [← sub_eq_zero, ← neg_eq_zero, ← sub_eq_zero.2 this]
    abel
  · have h1 : IsSectionAlong (fun x y => -φ (u x y)) γ
        fun s => φ (pathClass (γ.subpath 0 s)) := fun s _ => by
      have h2 : γ ⁻¹' V (γ s) ∈ 𝓝 s :=
        γ.continuous.continuousAt.preimage_mem_nhds ((hVo _).mem_nhds (hxV _))
      have h3 : ∀ᶠ s' in 𝓝 s, ∀ r ∈ (univ : Set I), γ (Icc.convexComb s s' r) ∈ V (γ s) := by
        refine isCompact_univ.eventually_forall_of_forall_eventually fun r _ => ?_
        have h4 : Continuous fun q : I × I => γ (Icc.convexComb s q.1 q.2) :=
          γ.continuous.comp (Icc.continuous_convexComb_prod.comp (by fun_prop :
            Continuous fun q : I × I => (s, q.1, q.2)))
        exact h4.continuousAt.eventually_mem ((hVo _).mem_nhds (by simpa using hxV (γ s)))
      filter_upwards [h3] with s' hs'
      have h5 := hu _ _ _ (γ.subpath s s') fun r => hs' r (mem_univ r)
      rw [← pathClass_eq_of_homotopic ⟨Path.Homotopy.subpathTransSubpath γ 0 s s'⟩,
        pathClass_trans, h5, map_add, map_sub]
      abel
    rw [monodromy_eq h1, ← map_sub, ← pathClass_loop]
    have h2 := pathClass_eq_of_homotopic ⟨Path.Homotopy.subpathTransSubpath γ 0 0 1⟩
    rw [pathClass_trans] at h2
    rw [← h2, add_sub_cancel_left, Path.subpath_zero_one]
    exact congrArg φ (pathClass_cast _ _ _)

end PathClass

section Finiteness

/-- The monodromy of the principal bundle associated with a homomorphism `φ : A → B`. -/
theorem IsTorsorData.monodromy_map {A B X : Type*} [AddCommGroup A] [AddCommGroup B]
    [TopologicalSpace X] {t : X → X → A} (ht : IsTorsorData univ t) (φ : A →+ B) {x y : X}
    (γ : Path x y) : monodromy (fun x y => φ (t x y)) γ = φ (monodromy t γ) := by
  obtain ⟨n, hn⟩ := ht.exists_isSectionAlong γ.continuous
  have h : IsSectionAlong (fun x y => φ (t x y)) γ fun s => φ (n s) := fun s hs => by
    filter_upwards [hn s hs] with s' hs'
    rw [← map_add, ← map_add, hs']
  rw [monodromy_eq h, monodromy_eq hn, map_sub]

/-- **Principal bundles over compact spaces have finitely generated structure groups**: for a
principal bundle with the discrete abelian group `A` over a compact Hausdorff space there is a
finitely generated subgroup `B` of `A` such that the associated bundle with group `A ⧸ B` has a
section. -/
theorem IsTorsorData.exists_fg_isTorsorSection {A X : Type*} [AddCommGroup A] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {t : X → X → A} (ht : IsTorsorData univ t) :
    ∃ B : AddSubgroup A, B.FG ∧ ∃ m : X → A ⧸ B,
      IsTorsorSection univ (fun x y => (QuotientAddGroup.mk (t x y) : A ⧸ B)) m := by
  classical
  have h1 : ∀ x, ∃ K : Set X, IsCompact K ∧ K ∈ 𝓝 x ∧
      ∀ y ∈ K, ∀ᶠ z in 𝓝 y, t x z - t y z = t x y - t y y := fun x => by
    obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds (ht x (mem_univ x))
    exact ⟨K, hKc, hK, fun y hy => hKs hy⟩
  choose K hKc hK ht' using h1
  obtain ⟨F, -, hF⟩ := isCompact_univ.elim_nhds_subcover (fun x => interior (K x))
    fun x _ => interior_mem_nhds.2 (hK x)
  have hF' : ∀ y, ∃ i ∈ F, y ∈ interior (K i) := fun y => by simpa using hF (mem_univ y)
  choose i hiF hi using hF'
  have hKi : ∀ y, ∀ᶠ z in 𝓝 y, z ∈ K (i y) := fun y => mem_interior_iff_mem_nhds.1 (hi y)
  have hfin : ∀ j k, ((fun z => t j z - t k z) '' (K j ∩ K k)).Finite := fun j k => by
    let _ : TopologicalSpace A := ⊥
    have : DiscreteTopology A := ⟨rfl⟩
    refine (((hKc j).inter (hKc k)).image_of_continuousOn fun z hz => ?_).finite_of_discrete
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, nhds_discrete A, tendsto_pure]
    filter_upwards [ht' j z hz.1, ht' k z hz.2] with z' h1 h2
    rw [← sub_sub_sub_cancel_right _ _ (t z z'), h1, h2, sub_sub_sub_cancel_right]
  let T : Set A := ⋃ j ∈ F, ⋃ k ∈ F, (fun z => t j z - t k z) '' (K j ∩ K k)
  have hT : T.Finite := F.finite_toSet.biUnion fun j _ => F.finite_toSet.biUnion fun k _ => hfin j k
  refine ⟨AddSubgroup.closure T, (AddSubgroup.fg_iff _).2 ⟨T, rfl, hT⟩,
    fun y => -(t (i y) y : A), fun y _ => ?_⟩
  filter_upwards [hKi y, ht' _ y (mem_of_mem_nhds (hKi y))] with z hz h1
  have h2 : ((t (i y) z - t (i z) z : A) : A ⧸ AddSubgroup.closure T) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (mem_iUnion₂.2 ⟨_, hiF y,
      mem_iUnion₂.2 ⟨_, hiF z, z, ⟨hz, interior_subset (hi z)⟩, rfl⟩⟩))
  have h3 := congrArg (fun a : A => (a : A ⧸ AddSubgroup.closure T)) h1
  simp only [QuotientAddGroup.mk_sub] at h2 h3
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_eq_zero.1 h2, ← neg_sub, h3, neg_sub]

/-- **The first homology of a compact space** `X` which is path connected, locally path connected
and semilocally simply connected is finitely generated. -/
theorem fg_HOneInt [CompactSpace X] [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] : Module.Finite ℤ (HOneInt X) := by
  obtain ⟨t, ht, h⟩ := exists_isTorsorData_of_homology (AddMonoidHom.id (HOneInt X))
  obtain ⟨B, hB, m, hm⟩ := ht.exists_fg_isTorsorSection
  have h1 : B = ⊤ := eq_top_iff.2 fun c _ => by
    obtain ⟨γ, rfl⟩ := exists_loopHomology_eq (Classical.arbitrary X) c
    rw [← QuotientAddGroup.eq_zero_iff, ← AddMonoidHom.id_apply (HOneInt X) (loopHomology γ), ← h]
    exact (ht.monodromy_map (QuotientAddGroup.mk' B) γ).symm.trans
      ((monodromy_eq_sub hm γ).trans (sub_self _))
  have h2 : AddGroup.FG (HOneInt X) := AddGroup.fg_def.2 (h1 ▸ hB)
  convert Module.Finite.iff_addGroup_fg.2 h2
  exact Subsingleton.elim _ _

end Finiteness

end TopComb.Cech
