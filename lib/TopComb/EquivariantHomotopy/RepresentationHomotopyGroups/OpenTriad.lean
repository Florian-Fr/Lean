module

public import TopComb.EquivariantHomotopy.RepresentationHomotopyGroups.PathExcision
public import TopComb.EquivariantHomotopy.StableTheory.DoubleCylinder

/-!
# Excision for open triads without conditions on path components

Let `Y₁`, `Y₂` be open subsets which cover `Y`, let `y₀ ∈ Y₁ ∩ Y₂`, and let the inclusions
`Y₁ ∩ Y₂ → Y₁` and `Y₁ ∩ Y₂ → Y₂` have the disk lifting property in the dimensions `1, …, p` and
`1, …, q`. Then the inclusion of the space of paths in `Y₂` from `Y₁ ∩ Y₂` to `y₀` into the space
of paths in `Y` from `Y₁` to `y₀` has the disk lifting property in all dimensions `n < p + q`
(`TopComb.hasDiskLifting_pathInclusion_of_isOpen`).

There is no condition in dimension `0`: a path component of `Y₁` which does not meet `Y₂` plays no
role, since a path which ends at `y₀` does not enter it. For the proof `Y` is replaced by its
subspace `TopComb.triadCore Y₁ Y₂` of the points which are joined in `Y₁` or in `Y₂` to a point of
`Y₁ ∩ Y₂`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval TauCeti

namespace TopComb

variable {Y : Type*} [TopologicalSpace Y] {Y₁ Y₂ : Set Y} {y₀ : Y}

variable (Y₁ Y₂) in
/-- The points of `Y₁` which are joined in `Y₁` to a point of `Y₁ ∩ Y₂`. -/
def reachableIn : Set Y := {y | ∃ z ∈ Y₁ ∩ Y₂, JoinedIn Y₁ z y}

theorem reachableIn_subset : reachableIn Y₁ Y₂ ⊆ Y₁ := fun _ ⟨_, _, h⟩ ↦ h.target_mem

theorem inter_subset_reachableIn : Y₁ ∩ Y₂ ⊆ reachableIn Y₁ Y₂ := fun y hy ↦
  ⟨y, hy, JoinedIn.refl hy.1⟩

theorem mem_reachableIn_of_joinedIn {y y' : Y} (hy : y ∈ reachableIn Y₁ Y₂)
    (h : JoinedIn Y₁ y y') : y' ∈ reachableIn Y₁ Y₂ :=
  let ⟨z, hz, hzy⟩ := hy
  ⟨z, hz, hzy.trans h⟩

variable (Y₁ Y₂) in
/-- The points which are joined in `Y₁` or in `Y₂` to a point of `Y₁ ∩ Y₂`. -/
def triadCore : Set Y := reachableIn Y₁ Y₂ ∪ reachableIn Y₂ Y₁

theorem triadCore_comm : triadCore Y₁ Y₂ = triadCore Y₂ Y₁ := union_comm _ _

theorem inter_subset_triadCore : Y₁ ∩ Y₂ ⊆ triadCore Y₁ Y₂ :=
  inter_subset_reachableIn.trans subset_union_left

theorem mem_reachableIn_of_mem_triadCore {y : Y} (hy : y ∈ triadCore Y₁ Y₂) (h : y ∈ Y₁) :
    y ∈ reachableIn Y₁ Y₂ :=
  hy.elim id fun h' ↦ inter_subset_reachableIn ⟨h, reachableIn_subset h'⟩

theorem mem_triadCore_of_joinedIn_left {y y' : Y} (hy : y ∈ triadCore Y₁ Y₂)
    (h : JoinedIn Y₁ y y') : y' ∈ triadCore Y₁ Y₂ :=
  .inl (mem_reachableIn_of_joinedIn (mem_reachableIn_of_mem_triadCore hy h.source_mem) h)

theorem mem_triadCore_of_joinedIn_right {y y' : Y} (hy : y ∈ triadCore Y₁ Y₂)
    (h : JoinedIn Y₂ y y') : y' ∈ triadCore Y₁ Y₂ := by
  rw [triadCore_comm] at hy ⊢
  exact mem_triadCore_of_joinedIn_left hy h

/-- A path which ends in the core of an open triad stays in the core. -/
theorem mem_triadCore_of_path (ho₁ : IsOpen Y₁) (ho₂ : IsOpen Y₂) (hcov : Y₁ ∪ Y₂ = univ)
    (w : C(I, Y)) (h1 : w 1 ∈ triadCore Y₁ Y₂) (t : I) : w t ∈ triadCore Y₁ Y₂ := by
  let w' : C(ℝ, Y) := ⟨fun s ↦ w (projIcc 0 1 zero_le_one s), w.continuous.comp continuous_projIcc⟩
  have hw : ∀ s : I, w' s = w s := fun s ↦ congrArg w (projIcc_val _ s)
  have hloc : IsLocallyConstant fun s ↦ w' s ∈ triadCore Y₁ Y₂ := by
    refine (IsLocallyConstant.iff_exists_open _).2 fun s ↦ ?_
    -- A path connected neighbourhood which is mapped into `Y₁` or into `Y₂`.
    have key : ∀ A : Set Y, IsOpen A → w' s ∈ A →
        (∀ y y', y ∈ triadCore Y₁ Y₂ → JoinedIn A y y' → y' ∈ triadCore Y₁ Y₂) →
        ∃ U, IsOpen U ∧ s ∈ U ∧ ∀ s' ∈ U, (w' s' ∈ triadCore Y₁ Y₂) = (w' s ∈ triadCore Y₁ Y₂) := by
      intro A hA hs hAc
      obtain ⟨V, ⟨hV, hVc⟩, hVA⟩ := (path_connected_basis s).mem_iff.1
        ((hA.preimage w'.continuous).mem_nhds hs)
      refine ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.2 hV, fun s' hs' ↦ ?_⟩
      have hj : JoinedIn A (w' s) (w' s') :=
        ((hVc.image w'.continuous).joinedIn _ (mem_image_of_mem _ (mem_of_mem_nhds hV)) _
          (mem_image_of_mem _ (interior_subset hs'))).mono (image_subset_iff.2 hVA)
      exact propext ⟨fun h ↦ hAc _ _ h hj.symm, fun h ↦ hAc _ _ h hj⟩
    rcases hcov.symm.subset (mem_univ (w' s)) with h | h
    · exact key Y₁ ho₁ h fun _ _ ↦ mem_triadCore_of_joinedIn_left
    · exact key Y₂ ho₂ h fun _ _ ↦ mem_triadCore_of_joinedIn_right
  have := hloc.apply_eq_of_preconnectedSpace (t : ℝ) ((1 : I) : ℝ)
  simp only [hw] at this
  exact this.symm ▸ h1

variable (Y₁ Y₂) in
/-- The part of `Y₁` in the core, as a subset of the core. -/
def coreLeft : Set (triadCore Y₁ Y₂) := (↑) ⁻¹' Y₁

variable (Y₁ Y₂) in
/-- The part of `Y₂` in the core, as a subset of the core. -/
def coreRight : Set (triadCore Y₁ Y₂) := (↑) ⁻¹' Y₂

/-- If the inclusion `Y₁ ∩ Y₂ → Y₁` has the disk lifting property in the dimensions `1, …, p`, then
for the core of the triad it is `p`-connected. -/
theorem isNConnected_coreLeft {p : ℕ}
    (hp : ∀ k, 1 ≤ k → k ≤ p → HasDiskLifting (ContinuousMap.subtypeVal ((↑) ⁻¹' Y₂ : Set Y₁)) k) :
    (ContinuousMap.subtypeVal ((↑) ⁻¹' coreRight Y₁ Y₂ : Set (coreLeft Y₁ Y₂))).IsNConnected p := by
  refine isNConnected_of_hasDiskLifting fun k hk ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine (isNConnected_zero_of_joined fun y ↦ ?_).hasDiskLifting le_rfl
    obtain ⟨z, hz, h⟩ := mem_reachableIn_of_mem_triadCore y.1.2 y.2
    have hmem : ∀ t, h.somePath t ∈ triadCore Y₁ Y₂ := fun t ↦
      mem_triadCore_of_joinedIn_left (inter_subset_triadCore hz)
        ⟨⟨⟨fun s ↦ h.somePath (s * t), by fun_prop⟩, by simp, by simp⟩,
          fun s ↦ h.somePath_mem _⟩
    refine ⟨⟨⟨⟨z, inter_subset_triadCore hz⟩, hz.1⟩, hz.2⟩, ⟨⟨⟨fun t ↦
      ⟨⟨h.somePath t, hmem t⟩, h.somePath_mem t⟩, by fun_prop⟩, ?_, ?_⟩⟩⟩
    · exact Subtype.ext (Subtype.ext h.somePath.source)
    · exact Subtype.ext (Subtype.ext h.somePath.target)
  · intro a b hab
    obtain ⟨a', ha', L, hL0, hL1, hLb⟩ := hp k hk0 hk
      ⟨fun x ↦ ⟨⟨(a x).1.1, (a x).1.2⟩, (a x).2⟩, by fun_prop⟩
      ⟨fun x ↦ ⟨(b x).1, (b x).2⟩, by fun_prop⟩ fun x ↦
        Subtype.ext (congrArg (fun y : coreLeft Y₁ Y₂ ↦ (y.1 : Y)) (hab x))
    have hL : ∀ p, ((L p : Y₁) : Y) ∈ triadCore Y₁ Y₂ := fun p ↦ by
      refine mem_triadCore_of_joinedIn_left (y := (L (0, p.2)).1) ?_
        ⟨⟨⟨fun s ↦ (L (s * p.1, p.2)).1, by fun_prop⟩, ?_, ?_⟩, fun s ↦ (L (s * p.1, p.2)).2⟩
      · rw [hL0]
        exact (b p.2).1.2
      · simp
      · simp
    have ha'c : ∀ x, ((a' x).1.1 : Y) ∈ triadCore Y₁ Y₂ := fun x ↦
      inter_subset_triadCore ⟨(a' x).1.2, (a' x).2⟩
    refine ⟨⟨fun x ↦ ⟨⟨⟨(a' x).1.1, ha'c x⟩, (a' x).1.2⟩, (a' x).2⟩, by fun_prop⟩, fun x ↦ ?_,
      ⟨fun p ↦ ⟨⟨(L p).1, hL p⟩, (L p).2⟩, by fun_prop⟩, fun x ↦ ?_, fun x ↦ ?_, fun t x ↦ ?_⟩
    · exact Subtype.ext (Subtype.ext (Subtype.ext
        (congrArg (fun y : ((↑) ⁻¹' Y₂ : Set Y₁) ↦ ((y : Y₁) : Y)) (ha' x))))
    · exact Subtype.ext (Subtype.ext (congrArg (fun y : Y₁ ↦ (y : Y)) (hL0 x)))
    · exact Subtype.ext (Subtype.ext (congrArg (fun y : Y₁ ↦ (y : Y)) (hL1 x)))
    · exact Subtype.ext (Subtype.ext (congrArg (fun y : Y₁ ↦ (y : Y)) (hLb t x)))

/-- If the inclusion `Y₁ ∩ Y₂ → Y₂` has the disk lifting property in the dimensions `1, …, q`, then
for the core of the triad it is `q`-connected. -/
theorem isNConnected_coreRight {q : ℕ}
    (hq : ∀ k, 1 ≤ k → k ≤ q → HasDiskLifting (ContinuousMap.subtypeVal ((↑) ⁻¹' Y₁ : Set Y₂)) k) :
    (ContinuousMap.subtypeVal ((↑) ⁻¹' coreLeft Y₁ Y₂ : Set (coreRight Y₁ Y₂))).IsNConnected q := by
  have h := isNConnected_coreLeft hq
  let e : triadCore Y₁ Y₂ ≃ₜ triadCore Y₂ Y₁ := Homeomorph.setCongr triadCore_comm
  let i : C(((↑) ⁻¹' coreLeft Y₁ Y₂ : Set (coreRight Y₁ Y₂)),
      ((↑) ⁻¹' coreRight Y₂ Y₁ : Set (coreLeft Y₂ Y₁))) :=
    ⟨fun x ↦ ⟨⟨e x.1.1, x.1.2⟩, x.2⟩, by fun_prop⟩
  let j : C(coreRight Y₁ Y₂, coreLeft Y₂ Y₁) := ⟨fun x ↦ ⟨e x.1, x.2⟩, by fun_prop⟩
  let r : C(((↑) ⁻¹' coreRight Y₂ Y₁ : Set (coreLeft Y₂ Y₁)),
      ((↑) ⁻¹' coreLeft Y₁ Y₂ : Set (coreRight Y₁ Y₂))) :=
    ⟨fun x ↦ ⟨⟨e.symm x.1.1, x.1.2⟩, x.2⟩, by fun_prop⟩
  let s : C(coreLeft Y₂ Y₁, coreRight Y₁ Y₂) := ⟨fun x ↦ ⟨e.symm x.1, x.2⟩, by fun_prop⟩
  exact isNConnected_of_homotopyRetract h i j r s (fun _ ↦ rfl) (fun _ ↦ rfl)
    (ContinuousMap.Homotopy.refl (ContinuousMap.id _))
    (ContinuousMap.Homotopy.refl (ContinuousMap.id _)) fun _ _ ↦ rfl

/-- **Excision for open triads.** Let `Y₁`, `Y₂` be open and cover `Y`, let `y₀ ∈ Y₁ ∩ Y₂`, and let
the inclusions `Y₁ ∩ Y₂ → Y₁` and `Y₁ ∩ Y₂ → Y₂` have the disk lifting property in the dimensions
`1, …, p` and `1, …, q`. Then the inclusion of the space of paths in `Y₂` from `Y₁ ∩ Y₂` to `y₀`
into the space of paths in `Y` from `Y₁` to `y₀` has the disk lifting property in every dimension
`n < p + q`. -/
theorem hasDiskLifting_pathInclusion_of_isOpen (ho₁ : IsOpen Y₁) (ho₂ : IsOpen Y₂)
    (hcov : Y₁ ∪ Y₂ = univ) (h₁ : y₀ ∈ Y₁) (h₂ : y₀ ∈ Y₂) {p q n : ℕ}
    (hp : ∀ k, 1 ≤ k → k ≤ p → HasDiskLifting (ContinuousMap.subtypeVal ((↑) ⁻¹' Y₂ : Set Y₁)) k)
    (hq : ∀ k, 1 ≤ k → k ≤ q → HasDiskLifting (ContinuousMap.subtypeVal ((↑) ⁻¹' Y₁ : Set Y₂)) k)
    (hn : n < p + q) : HasDiskLifting (pathInclusion Y₁ Y₂ h₂) n := by
  have h₀ : y₀ ∈ triadCore Y₁ Y₂ := inter_subset_triadCore ⟨h₁, h₂⟩
  have hc := hasDiskLifting_constPath (Y₁ := coreLeft Y₁ Y₂) (Y₂ := coreRight Y₁ Y₂)
    (ho₁.preimage continuous_subtype_val) (ho₂.preimage continuous_subtype_val)
    (eq_univ_of_forall fun y ↦ hcov.symm.subset (mem_univ (y : Y)))
    (isNConnected_coreLeft hp) (isNConnected_coreRight hq) hn
  have hP := hasDiskLifting_pathInclusion_of_constPath (y₀ := ⟨y₀, h₀⟩) hc h₂
  have hmem : ∀ (w : PathsFromTo Y₁ {y₀}) t, w.1 t ∈ triadCore Y₁ Y₂ := fun w ↦
    mem_triadCore_of_path ho₁ ho₂ hcov w.1 (by rw [w.2.2]; exact h₀)
  have hmem' : ∀ (w : PathsFromTo ((↑) ⁻¹' Y₁ : Set Y₂) {(⟨y₀, h₂⟩ : Y₂)}) t,
      ((w.1 t : Y₂) : Y) ∈ triadCore Y₁ Y₂ := fun w ↦ hmem (pathInclusion Y₁ Y₂ h₂ w)
  let i : C(PathsFromTo ((↑) ⁻¹' Y₁ : Set Y₂) {(⟨y₀, h₂⟩ : Y₂)},
      PathsFromTo ((↑) ⁻¹' coreLeft Y₁ Y₂ : Set (coreRight Y₁ Y₂))
        {(⟨⟨y₀, h₀⟩, h₂⟩ : coreRight Y₁ Y₂)}) :=
    pathsCurry ⟨fun p ↦ ⟨⟨(p.2.1 p.1 : Y₂), hmem' p.2 p.1⟩, (p.2.1 p.1).2⟩, by
        have := continuous_pathsFromTo_eval (A := ((↑) ⁻¹' Y₁ : Set Y₂))
          (B := {(⟨y₀, h₂⟩ : Y₂)}) continuous_snd (continuous_fst (X := I))
        exact ((continuous_subtype_val.comp this).subtype_mk _).subtype_mk _⟩
      (fun w ↦ w.2.1) fun w ↦ Subtype.ext (Subtype.ext
        (congrArg (fun y : Y₂ ↦ (y : Y)) (pathsFromTo_end w)))
  let j : C(PathsFromTo Y₁ {y₀}, PathsFromTo (coreLeft Y₁ Y₂) {(⟨y₀, h₀⟩ : triadCore Y₁ Y₂)}) :=
    pathsCurry ⟨fun p ↦ ⟨p.2.1 p.1, hmem p.2 p.1⟩,
        (continuous_pathsFromTo_eval continuous_snd continuous_fst).subtype_mk _⟩
      (fun w ↦ w.2.1) fun w ↦ Subtype.ext w.2.2
  let r' : C(coreRight Y₁ Y₂, Y₂) := ⟨fun x ↦ ⟨(x.1 : Y), x.2⟩, by fun_prop⟩
  let r : C(PathsFromTo ((↑) ⁻¹' coreLeft Y₁ Y₂ : Set (coreRight Y₁ Y₂))
        {(⟨⟨y₀, h₀⟩, h₂⟩ : coreRight Y₁ Y₂)},
      PathsFromTo ((↑) ⁻¹' Y₁ : Set Y₂) {(⟨y₀, h₂⟩ : Y₂)}) :=
    pathsFromToMap r' (fun _ h ↦ h)
      fun x h ↦ Subtype.ext (congrArg (fun y : coreRight Y₁ Y₂ ↦ (y.1 : Y)) h)
  let s : C(PathsFromTo (coreLeft Y₁ Y₂) {(⟨y₀, h₀⟩ : triadCore Y₁ Y₂)}, PathsFromTo Y₁ {y₀}) :=
    pathsFromToMap (ContinuousMap.subtypeVal _) (fun _ h ↦ h) fun x h ↦ congrArg Subtype.val h
  exact hP.of_homotopyRetract i j r s (fun _ ↦ rfl) (fun _ ↦ rfl)
    (ContinuousMap.Homotopy.refl (ContinuousMap.id _))
    (ContinuousMap.Homotopy.refl (ContinuousMap.id _)) fun _ _ ↦ rfl

end TopComb
