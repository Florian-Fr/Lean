module

public import AdmissiblePrescribable.PLTop.GPTransfer

@[expose] public section

/-!
# Changing the cells of a general-position statement

The use-site adapter of C1♭ (`StepPre.exists_adapt`, `PLTop/DisjSurgery.lean`) applies C5 to a
cell family that refines the faces of `K` on the fixed part. These lemmas move `GPOn` and `GPRel`
between two cell families:
* `GPOn.of_sub`, `GPRel.of_sub`: to a family whose cells lie in cells of the old one, with the
  same dimension bound (and to smaller `W`, `b`);
* `GPRel.of_cover`: from a finite family that covers the points of `W` of the old cells, with a
  background that agrees on `W`;
* `GPRel.isPieceInjOn_of_closure`: non-degeneracy on a set that is the closure of its interior
  (`GPRel.isPieceInjOn` for PL balls).
-/

noncomputable section

open Set Filter Topology Module

namespace AdmissiblePrescribable

variable {M p d : ℕ} {ι κ : Type*} {C : ι → Set (Fin M → ℝ)} {n : ι → ℕ}
  {C' : κ → Set (Fin M → ℝ)} {n' : κ → ℕ}

/-- `GPOn` passes to a family whose cells lie in old cells of the same (or larger) dimension
bound, and to a smaller `W`. -/
theorem GPOn.of_sub {Z : (Fin M → ℝ) → Fin d → ℝ} {W W' : Set (Fin M → ℝ)}
    (h : GPOn C n Z W) (ρ : κ → ι) (hC : ∀ k, C' k ⊆ C (ρ k)) (hn : ∀ k, n (ρ k) ≤ n' k)
    (hW : W' ⊆ W) : GPOn C' n' Z W' := by
  intro m k hm
  refine (h m (ρ ∘ k) hm).mono (fun z hz => ⟨fun j => ⟨hC _ (hz.1 j).1, hW (hz.1 j).2⟩, hz.2⟩) ?_
  have : ∑ j, (n (ρ (k j)) : ℤ) ≤ ∑ j, (n' (k j) : ℤ) :=
    Finset.sum_le_sum fun j _ => by exact_mod_cast hn (k j)
  simp only [Function.comp_apply]
  linarith

/-- `GPRel` passes to a smaller ball part `b'`, a smaller `W`, and a family whose cells lie in old
cells of the same (or larger) dimension bound. -/
theorem GPRel.of_sub {b b' : Set (Fin p → ℝ)} {F : (Fin p → ℝ) → Fin d → ℝ}
    {Z : (Fin M → ℝ) → Fin d → ℝ} {W W' : Set (Fin M → ℝ)} (h : GPRel b F C n Z W)
    (hb : b' ⊆ b) (ρ : κ → ι) (hC : ∀ k, C' k ⊆ C (ρ k)) (hn : ∀ k, n (ρ k) ≤ n' k)
    (hW : W' ⊆ W) : GPRel b' F C' n' Z W' := by
  intro a c k ha hac
  refine (h a c (ρ ∘ k) ha hac).mono (fun w hw => ⟨fun i => hb (hw.1 i), hw.2.1,
    fun j => ⟨hC _ (hw.2.2.1 j).1, hW (hw.2.2.1 j).2⟩, hw.2.2.2⟩) ?_
  have : ∑ j, (n (ρ (k j)) : ℤ) ≤ ∑ j, (n' (k j) : ℤ) :=
    Finset.sum_le_sum fun j _ => by exact_mod_cast hn (k j)
  simp only [Function.comp_apply]
  linarith

/-- `GPRel` passes from a finite family `C'` to a family `C` whose points in `W` lie in cells of
`C'` of no larger dimension bound, for a background `Z` that agrees with `Z'` on `W`. -/
theorem GPRel.of_cover [Finite κ] {b : Set (Fin p → ℝ)} {F : (Fin p → ℝ) → Fin d → ℝ}
    {Z Z' : (Fin M → ℝ) → Fin d → ℝ} {W : Set (Fin M → ℝ)} (h : GPRel b F C' n' Z' W)
    (hcov : ∀ i, ∀ x ∈ C i, x ∈ W → ∃ k, x ∈ C' k ∧ n' k ≤ n i) (hZ : EqOn Z Z' W) :
    GPRel b F C n Z W := by
  classical
  intro a c k ha hac
  have hsub : relMultiSet b F C Z W a k ⊆
      ⋃ κs ∈ {κs : Fin c → κ | ∀ j, n' (κs j) ≤ n (k j)}, relMultiSet b F C' Z' W a κs := by
    intro w hw
    choose κs hκs hκn using fun j => hcov (k j) (w.2 j) (hw.2.2.1 j).1 (hw.2.2.1 j).2
    refine mem_biUnion (x := κs) hκn ⟨hw.1, hw.2.1, fun j => ⟨hκs j, (hw.2.2.1 j).2⟩,
      hw.2.2.2.1, hw.2.2.2.2.1, fun i j => ?_⟩
    rw [hw.2.2.2.2.2 i j, hZ (hw.2.2.1 j).2]
  refine (DimLE.biUnion (Set.toFinite _) fun κs hκs => (h a c κs ha hac).mono subset_rfl ?_).mono
    hsub le_rfl
  have : ∑ j, (n' (κs j) : ℤ) ≤ ∑ j, (n (k j) : ℤ) :=
    Finset.sum_le_sum fun j _ => by exact_mod_cast hκs j
  linarith

/-- **Non-degeneracy from relative general position** on a set that is the closure of its
interior (as `GPRel.isPieceInjOn` for PL balls). -/
theorem GPRel.isPieceInjOn_of_closure {C : ι → Set (Fin M → ℝ)} {n : ι → ℕ}
    {Z : (Fin M → ℝ) → Fin d → ℝ} {W : Set (Fin M → ℝ)} {b : Set (Fin p → ℝ)}
    {F : (Fin p → ℝ) → Fin d → ℝ} (hb : b ⊆ closure (interior b))
    (hF : TauCeti.IsPiecewiseAffineOn F b) (hp : p ≤ d) (hrel : GPRel b F C n Z W) :
    IsPieceInjOn F b := by
  have hdim := hrel 2 0 Fin.elim0 (by norm_num) le_rfl
  have hpairs : DimLE {z : Fin 2 → Fin p → ℝ | z 0 ∈ b ∧ z 1 ∈ b ∧ z 0 ≠ z 1 ∧ F (z 0) = F (z 1)}
      (2 * p - d) := by
    refine (hdim.image (LinearMap.fst ℝ (Fin 2 → Fin p → ℝ)
      (Fin 0 → Fin M → ℝ)).toAffineMap).mono ?_ (le_of_eq ?_)
    · rintro z ⟨h0, h1, hne, hz⟩
      refine ⟨(z, Fin.elim0), ⟨fun i => ?_, fun i j hij => ?_, fun j => j.elim0,
        Function.injective_of_subsingleton _, fun i i' => ?_, fun i j => j.elim0⟩, rfl⟩
      · fin_cases i
        · exact h0
        · exact h1
      · fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij hne
        · exact absurd hij.symm hne
        · rfl
      · fin_cases i <;> fin_cases i' <;> simp [hz]
    · simp
  refine isPieceInjOn_of_dimLE_pairs ⊤ (fun x _ => AffineSubspace.mem_top ℝ _ x) ?_ hF ?_ hpairs
  · refine hb.trans (closure_mono fun u hu => ⟨interior_subset hu, ?_⟩)
    filter_upwards [mem_interior_iff_mem_nhds.1 hu] with v hv _ using hv
  · rw [AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun]
    have : (p : ℤ) ≤ d := by exact_mod_cast hp
    linarith

/-- A PL ball is the closure of its interior. -/
theorem IsPLBall.subset_closure_interior {k : ℕ} {B : Set (Fin k → ℝ)} (hB : IsPLBall k B) :
    B ⊆ closure (interior B) := by
  obtain ⟨φ, hφ, -, hφb, hφint⟩ := hB
  have hcube : closure (interior (unitCube k)) = unitCube k := by
    rw [interior_unitCube, closure_pi_set, unitCube_eq_pi]
    simp only [closure_Ioo zero_ne_one]
  rw [← hφint, ← hφb]
  calc φ '' unitCube k = φ '' closure (interior (unitCube k)) := by rw [hcube]
    _ ⊆ closure (φ '' interior (unitCube k)) :=
      ContinuousOn.image_closure (by rw [hcube]; exact hφ.continuousOn)

/-- A finite intersection of polyhedra is a polyhedron. -/
theorem isPolyhedron_biInter {E α : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (s : Finset α) {S : α → Set E} (h : ∀ a ∈ s, IsPolyhedron (S a)) :
    IsPolyhedron (⋂ a ∈ s, S a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolyhedron_univ
  | insert a s ha ih =>
    rw [Finset.set_biInter_insert]
    exact (h a (Finset.mem_insert_self a s)).inter
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- The complement of an open ball (sup metric) of `ℝ^m` is a polyhedron. -/
theorem isPolyhedron_compl_ball {m : ℕ} (c : Fin m → ℝ) {r : ℝ} (hr : 0 < r) :
    IsPolyhedron (Metric.ball c r)ᶜ := by
  have : (Metric.ball c r)ᶜ = ⋃ q : Fin m ⊕ Fin m, Sum.elim
      (fun j => (fun x : Fin m → ℝ => x j) ⁻¹' Iic (c j - r))
      (fun j => (fun x : Fin m → ℝ => x j) ⁻¹' Ici (c j + r)) q := by
    ext x
    simp only [mem_compl_iff, Metric.mem_ball, dist_pi_lt_iff hr, Real.dist_eq, not_forall,
      not_lt, mem_iUnion, Sum.exists, Sum.elim_inl, Sum.elim_inr, mem_preimage, mem_Iic, mem_Ici]
    constructor
    · rintro ⟨j, hj⟩
      rcases le_abs'.1 hj with h | h
      · exact Or.inl ⟨j, by linarith⟩
      · exact Or.inr ⟨j, by linarith⟩
    · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
      · exact ⟨j, le_abs'.2 (Or.inl (by linarith))⟩
      · exact ⟨j, le_abs'.2 (Or.inr (by linarith))⟩
  rw [this]
  refine isPolyhedron_iUnion fun q => isPolyhedron_of_isConvexPolyhedron ?_
  rcases q with j | j
  · exact (isConvexPolyhedron_Iic _).preimage
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).toContinuousAffineMap
  · exact (isConvexPolyhedron_Ici _).preimage
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).toContinuousAffineMap

end AdmissiblePrescribable
