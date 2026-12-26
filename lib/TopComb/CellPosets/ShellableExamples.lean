module

public import TopComb.CellPosets.CWPosets
public import TopComb.Shelling.LexPoset
public import TopComb.SubwordComplexes.BruhatShelling

/-!
# Regular CW spheres from labelings and from the Bruhat order

* `TopComb.CellPosets.exists_regular_sphere_of_hasImprovements`: let `P` be a finite thin graded
  poset with least and greatest element and with an EL-labeling, or more generally with a labeling
  of the covering relations with improvements. Then the open interval from `⊥` to `⊤` is the face
  poset of a regular CW sphere.
* `TopComb.CellPosets.hasSphericalLowerIntervals_bruhat`,
  `TopComb.CellPosets.isCWPoset_bruhat`: the intervals of the Bruhat order of a Coxeter group are CW
  posets.
* `TopComb.CellPosets.exists_regular_sphere_bruhat`: **Björner's theorem on the Bruhat order.** An
  open Bruhat interval `(u, v)` with `ℓ v = ℓ u + d + 2` is the face poset of a regular CW structure
  on the sphere of dimension `d`.

## References

* A. Björner, *Posets, regular CW complexes and Bruhat order*, European J. Combin. 5 (1984), 7–16.
* A. Björner, M. Wachs, *Bruhat order of Coxeter groups and shellability*, Adv. Math. 43 (1982),
  87–100.
-/

@[expose] public section

noncomputable section

open Set Metric Topology AbstractSimplicialComplex TauCeti
open TauCeti.AbstractSimplicialComplex (orderComplex mem_orderComplex_iff)

universe u w

namespace TopComb.CellPosets

/-! ### Labelings -/

/-- **Thin posets with an EL-labeling are face posets of regular CW spheres** (A. Björner, 1984).
Let `P` be a finite graded poset of rank `d + 2` with least and greatest element in which every
interval of rank two has four elements. If the covering relations have a labeling with improvements,
for instance an EL-labeling (`TopComb.AcyclicCat.IsELLabeling`), then the open interval from `⊥` to
`⊤` is the face poset of a regular CW structure on its order complex, and this is a sphere of
dimension `d`. -/
theorem exists_regular_sphere_of_hasImprovements {P : Type u} [PartialOrder P] [BoundedOrder P]
    [GradeOrder ℕ P] [Finite P] (hP : Order.IsThinPoset P) {d : ℕ}
    (hrank : grade ℕ (⊤ : P) = grade ℕ (⊥ : P) + (d + 2)) {Λ : Type w} [Preorder Λ]
    {ℓ : AcyclicCat.ArrowLabeling P Λ} (hℓ : AcyclicCat.HasImprovements ℓ) :
    Nonempty ((orderComplex (Ioo (⊥ : P) ⊤)).Realization ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ∧
    ∃ _ : CWComplex (univ : Set (orderComplex (Ioo (⊥ : P) ⊤)).Realization),
      CW.IsRegularCW (univ : Set (orderComplex (Ioo (⊥ : P) ⊤)).Realization) ∧
      RelCWComplex.Finite (univ : Set (orderComplex (Ioo (⊥ : P) ⊤)).Realization) ∧
      Nonempty (Ioo (⊥ : P) ⊤ ≃o CW.FacePoset (orderComplex (Ioo (⊥ : P) ⊤)).Realization) := by
  have hne : Nonempty (Ioo (⊥ : P) ⊤) := by
    by_contra hE
    have hlt : (⊥ : P) < ⊤ := bot_le.lt_of_ne fun h => by
      rw [← h] at hrank
      omega
    have hcov : (⊥ : P) ⋖ ⊤ := ⟨hlt, fun z h₁ h₂ => hE ⟨z, h₁, h₂⟩⟩
    have := Order.covBy_iff_add_one_eq.1 (hcov.grade ℕ)
    omega
  refine exists_regular_sphere_of_isThinPoset hP hrank ?_
  rw [AbstractSimplicialComplex.isShellable_def, isShellable_iff_isNonpureShellable]
  refine ⟨isNonpureShellable_orderComplex_of_hasImprovements
    (ι := OrderEmbedding.subtype (· ∈ Ioo (⊥ : P) ⊤)) (fun x => ?_) hℓ, ?_⟩
  · simp [bot_lt_iff_ne_bot, lt_top_iff_ne_top]
  · have h := Order.isPure_orderComplex_Ioo (⊥ : P) ⊤
    rwa [show grade ℕ (⊤ : P) - grade ℕ (⊥ : P) - 2 = d by omega] at h

/-! ### The Bruhat order -/

section Bruhat

open BruhatPoset

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {u v : BruhatPoset cs}

/-- Open Bruhat intervals are spheres; the sphere of dimension `-1` is empty. -/
theorem exists_homeomorph_sphere_bruhat (h : u < v) : ∃ n : ℕ,
    Nonempty ((orderComplex (Ioo u v)).Realization ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  by_cases hcov : u ⋖ v
  · have : IsEmpty (Ioo u v) := ⟨fun x => hcov.2 x.2.1 x.2.2⟩
    exact ⟨0, nonempty_homeomorph_sphere_of_isEmpty _⟩
  · have hlt : grade ℕ u < grade ℕ v := grade_strictMono h
    have hne : grade ℕ u + 1 ≠ grade ℕ v := fun h' => by
      obtain ⟨x, h₁, h₂⟩ := (not_covBy_iff h).mp hcov
      have h₃ : grade ℕ u < grade ℕ x := grade_strictMono h₁
      have h₄ : grade ℕ x < grade ℕ v := grade_strictMono h₂
      omega
    rw [grade_eq, grade_eq] at hlt hne
    exact ⟨_, nonempty_homeomorph_sphere_Ioo (d := cs.length (val v) - cs.length (val u) - 2) h.le
      (by omega)⟩

/-- The open Bruhat intervals satisfy the condition on the lower intervals. -/
theorem hasSphericalLowerIntervals_bruhat (u v : BruhatPoset cs) :
    HasSphericalLowerIntervals (Ioo u v) := by
  classical
  intro q
  obtain ⟨n, ⟨e⟩⟩ := exists_homeomorph_sphere_bruhat q.2.1
  let f : Iio q ≃o Ioo u q.1 :=
    { toFun := fun p => ⟨p.1.1, p.1.2.1, p.2⟩
      invFun := fun p => ⟨⟨p.1, p.2.1, p.2.2.trans q.2.2⟩, p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact ⟨n, ⟨(Nerve.orderComplexHomeomorphOfOrderIso f).trans e⟩⟩

/-- **Closed Bruhat intervals are CW posets** (A. Björner, 1984). -/
theorem isCWPoset_bruhat (h : u < v) : letI : Fact (u ≤ v) := ⟨h.le⟩; IsCWPoset (Icc u v) := by
  classical
  let _ : Fact (u ≤ v) := ⟨h.le⟩
  refine ⟨⟨⟨u, left_mem_Icc.mpr h.le⟩, ⟨v, right_mem_Icc.mpr h.le⟩,
    fun h' => h.ne (congrArg Subtype.val h')⟩, fun x hx => ?_⟩
  obtain ⟨n, ⟨e⟩⟩ := exists_homeomorph_sphere_bruhat (show u < x.1 from hx)
  let f : Ioo ⊥ x ≃o Ioo u x.1 :=
    { toFun := fun p => ⟨p.1.1, p.2.1, p.2.2⟩
      invFun := fun p => ⟨⟨p.1, p.2.1.le, p.2.2.le.trans x.2.2⟩, p.2.1, p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact ⟨n, ⟨(Nerve.orderComplexHomeomorphOfOrderIso f).trans e⟩⟩

/-- **Björner's theorem on the Bruhat order** (A. Björner, *Posets, regular CW complexes and Bruhat
order*, 1984). Let `u ≤ v` in the Bruhat order of a Coxeter group with `ℓ v = ℓ u + d + 2`. The open
interval `(u, v)` is the face poset of a finite regular CW complex that is homeomorphic to the
sphere of dimension `d`. -/
theorem exists_regular_sphere_bruhat {d : ℕ} (huv : u ≤ v)
    (hd : cs.length (val v) = cs.length (val u) + d + 2) :
    Nonempty ((orderComplex (Ioo u v)).Realization ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ∧
    ∃ _ : CWComplex (univ : Set (orderComplex (Ioo u v)).Realization),
      CW.IsRegularCW (univ : Set (orderComplex (Ioo u v)).Realization) ∧
      RelCWComplex.Finite (univ : Set (orderComplex (Ioo u v)).Realization) ∧
      Nonempty (Ioo u v ≃o CW.FacePoset (orderComplex (Ioo u v)).Realization) := by
  obtain ⟨C, h1, h2, φ, -⟩ := exists_isRegularCW (hasSphericalLowerIntervals_bruhat u v)
  exact ⟨nonempty_homeomorph_sphere_Ioo huv hd, C, h1, h2, ⟨φ⟩⟩

end Bruhat

end TopComb.CellPosets
