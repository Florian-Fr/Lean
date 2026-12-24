module

public import TopComb.HomPlus.FirstPageArcs
public import TopComb.HomPlus.SecondPageFull

/-!
# The first page for `Hom₊(C_m, K_n)` in the columns `p < m - 1`

The entries `E₁^{p,q}` of the spectral sequence of the filtration by the support depend only on the
cells whose support has at most `p + 1` elements. Hence the description of the first page by arc
pictures for the cells of `Hom₊(C_m, K_n)` with proper support holds for the complex of all cells in
the columns `p < m - 1`, together with the differentials `d₁` between these columns.

* `JoinComplex.firstEntryEquiv`, `JoinComplex.d_firstEntryEquiv`: the comparison of the entries of
  two complexes.
* `JoinComplex.fullFirstPageEquiv`: the functions on the arc pictures with `p + 1` vertices and `t`
  arcs are the elements of `E₁^{p,t(n-2)}` for `Hom₊(C_m, K_n)`, if `p + 1 < m`.
* `JoinComplex.d_fullFirstPageEquiv`: the differential `d₁` in these terms, for `p + 2 < m`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.3.2, pp. 356–357.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.JoinComplex

universe u

section Compare

variable {V W : Type u} [Fintype V] [LinearOrder V] [LinearOrder W] {R : Type u} [CommRing R]
  {L L' : JoinComplex V W} {M : ModuleCat.{u} R} {p q N : ℕ}

theorem mem_natZ_one_transferCochain (h : ∀ η, #(supp η) ≤ p + 1 → (η ∈ L ↔ η ∈ L'))
    {x : L.Cell N → M} (hx : x ∈ CochainFiltration.natZ (suppFiltration R L M) 1 p N) :
    transferCochain R L L' M N x ∈ CochainFiltration.natZ (suppFiltration R L' M) 1 p N := by
  obtain ⟨h₁, h₂⟩ := mem_natZ_one_iff.1 hx
  refine mem_natZ_one_iff.2 ⟨fun η hη => ?_, fun η hη => ?_⟩
  · rw [valueAt_transferCochain x (h η (by omega)).1, h₁ η hη]
  · by_cases hL' : η ∈ L'
    swap
    · exact cellCob_of_notMem hL' _
    have hL := (h η hη).2 hL'
    rw [← h₂ η hη, cellCob_of_mem hL', cellCob_of_mem hL, totalCob_apply, totalCob_apply]
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => congrArg _ ?_
    exact valueAt_transferCochain x fun _ => L'.lower (eraseAt_le η v w) hL'

/-- Two cochains with the same values on the cells with small support have the same class in the
first page. -/
theorem firstClass_congr (hN : (p : ℤ) + q = N) {x y : L.Cell N → M}
    (hx : x ∈ CochainFiltration.natZ (suppFiltration R L M) 1 p N)
    (hy : y ∈ CochainFiltration.natZ (suppFiltration R L M) 1 p N)
    (h : ∀ η, #(supp η) = p + 1 → valueAt x η = valueAt y η) :
    firstClass R L M hN ⟨x, hx⟩ = firstClass R L M hN ⟨y, hy⟩ := by
  rw [← sub_eq_zero, ← LinearMap.map_sub]
  change firstClass R L M hN ⟨x - y, _⟩ = 0
  refine (firstClass_eq_zero_iff hN _ _).2 ⟨0, hasLevel_zero, ?_⟩
  rw [map_zero, map_zero, add_zero]
  funext η
  by_cases hη : #(supp η) = p + 1
  · rw [level_of_eq hη, valueAt_sub, Pi.sub_apply, h η hη, sub_self]
    rfl
  · exact level_of_ne hη _

theorem firstClass_eq_zero_iff_transferCochain (h : ∀ η, #(supp η) ≤ p + 1 → (η ∈ L ↔ η ∈ L'))
    (hN : (p : ℤ) + q = N) (x : L.Cell N → M)
    (hx : x ∈ CochainFiltration.natZ (suppFiltration R L M) 1 p N) :
    firstClass R L' M hN ⟨_, mem_natZ_one_transferCochain h hx⟩ = 0 ↔
      firstClass R L M hN ⟨x, hx⟩ = 0 := by
  have hval : level (p + 1) (valueAt (transferCochain R L L' M N x)) =
      level (p + 1) (valueAt x) := by
    funext η
    by_cases hη : #(supp η) = p + 1
    · rw [level_of_eq hη, level_of_eq hη, valueAt_transferCochain x (h η hη.le).1]
    · rw [level_of_ne hη, level_of_ne hη]
  have hcob : ∀ {l : (V → Finset W) → M},
      level (p + 1) (cellCob L l) = level (p + 1) (cellCob L' l) := by
    intro l
    funext η
    by_cases hη : #(supp η) = p + 1
    · rw [level_of_eq hη, level_of_eq hη]
      by_cases hL : η ∈ L
      · rw [cellCob_of_mem hL, cellCob_of_mem ((h η hη.le).1 hL)]
      · rw [cellCob_of_notMem hL, cellCob_of_notMem fun h' => hL ((h η hη.le).2 h')]
    · rw [level_of_ne hη, level_of_ne hη]
  rw [firstClass_eq_zero_iff, firstClass_eq_zero_iff, hval]
  constructor
  · rintro ⟨l, hl, h₁⟩
    exact ⟨l, fun η hη => hl η fun h' => hη ⟨(h η h'.2.le).2 h'.1, h'.2⟩, by rw [h₁, hcob]⟩
  · rintro ⟨l, hl, h₁⟩
    exact ⟨l, fun η hη => hl η fun h' => hη ⟨(h η h'.2.le).1 h'.1, h'.2⟩, by rw [h₁, hcob]⟩

/-- **The entries `E₁^{p,q}` depend only on the cells whose support has at most `p + 1` elements.**
-/
theorem exists_firstEntryEquiv (h : ∀ η, #(supp η) ≤ p + 1 → (η ∈ L ↔ η ∈ L'))
    (hN : (p : ℤ) + q = N) :
    ∃ e : ((suppSS R L M).spectralSequence.page 1).X ((p : ℤ), (q : ℤ)) ≃ₗ[R]
        ((suppSS R L' M).spectralSequence.page 1).X ((p : ℤ), (q : ℤ)),
      ∀ (x : L.Cell N → M) (hx : x ∈ CochainFiltration.natZ (suppFiltration R L M) 1 p N),
        e (firstClass R L M hN ⟨x, hx⟩) =
          firstClass R L' M hN ⟨_, mem_natZ_one_transferCochain h hx⟩ := by
  let g : CochainFiltration.natZ (suppFiltration R L M) 1 p N →ₗ[R]
      ((suppSS R L' M).spectralSequence.page 1).X ((p : ℤ), (q : ℤ)) :=
    firstClass R L' M hN ∘ₗ (transferCochain R L L' M N).restrict
      fun _ hx => mem_natZ_one_transferCochain h hx
  have hsurj : Function.Surjective (firstClass R L M hN) :=
    CochainFiltration.surjective_natClass suppFiltration_anti d_mem_suppFiltration zero_le_one hN
  have hg : Function.Surjective g := fun y => by
    obtain ⟨⟨x, hx⟩, rfl⟩ := CochainFiltration.surjective_natClass suppFiltration_anti
      d_mem_suppFiltration zero_le_one hN y
    change L'.Cell N → M at x
    have hx₁ := mem_natZ_one_transferCochain (L := L') (L' := L) (fun η hη => (h η hη).symm) hx
    refine ⟨⟨_, hx₁⟩, firstClass_congr hN _ _ fun η hη => ?_⟩
    exact (valueAt_transferCochain (R := R) _ (h η hη.le).1).trans
      (valueAt_transferCochain x (h η hη.le).2)
  have hker : LinearMap.ker (firstClass R L M hN) = LinearMap.ker g := by
    ext x
    exact (firstClass_eq_zero_iff_transferCochain h hN x.1 x.2).symm
  have hex : ∀ x, (firstClass R L M hN).quotKerEquivOfSurjective hsurj (Submodule.Quotient.mk x) =
      firstClass R L M hN x := fun x => rfl
  refine ⟨((firstClass R L M hN).quotKerEquivOfSurjective hsurj).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (g.quotKerEquivOfSurjective hg)), fun x hx => ?_⟩
  rw [← hex, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

variable (R M) in
/-- The isomorphism of the entries `E₁^{p,q}` for two complexes with the same cells with at most
`p + 1` elements in the support. -/
def firstEntryEquiv (h : ∀ η, #(supp η) ≤ p + 1 → (η ∈ L ↔ η ∈ L')) (hN : (p : ℤ) + q = N) :
    ((suppSS R L M).spectralSequence.page 1).X ((p : ℤ), (q : ℤ)) ≃ₗ[R]
      ((suppSS R L' M).spectralSequence.page 1).X ((p : ℤ), (q : ℤ)) :=
  (exists_firstEntryEquiv h hN).choose

theorem firstEntryEquiv_firstClass (h : ∀ η, #(supp η) ≤ p + 1 → (η ∈ L ↔ η ∈ L'))
    (hN : (p : ℤ) + q = N) (x : L.Cell N → M)
    (hx : x ∈ CochainFiltration.natZ (suppFiltration R L M) 1 p N) :
    firstEntryEquiv R M h hN (firstClass R L M hN ⟨x, hx⟩) =
      firstClass R L' M hN ⟨_, mem_natZ_one_transferCochain h hx⟩ :=
  (exists_firstEntryEquiv h hN).choose_spec x hx

/-- **The comparison commutes with `d₁`**, if the two complexes have the same cells with at most
`p + 2` elements in the support. -/
theorem d_firstEntryEquiv (h : ∀ η, #(supp η) ≤ p + 1 → (η ∈ L ↔ η ∈ L'))
    (h' : ∀ η, #(supp η) ≤ p + 1 + 1 → (η ∈ L ↔ η ∈ L')) (hN : (p : ℤ) + q = N)
    (hN' : ((p + 1 : ℕ) : ℤ) + q = (N + 1 : ℕ))
    (y : ((suppSS R L M).spectralSequence.page 1).X ((p : ℤ), (q : ℤ))) :
    ((suppSS R L' M).spectralSequence.page 1).d ((p : ℤ), (q : ℤ)) (((p + 1 : ℕ) : ℤ), (q : ℤ))
        (firstEntryEquiv R M h hN y) =
      firstEntryEquiv R M h' hN'
        (((suppSS R L M).spectralSequence.page 1).d ((p : ℤ), (q : ℤ))
          (((p + 1 : ℕ) : ℤ), (q : ℤ)) y) := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := CochainFiltration.surjective_natClass suppFiltration_anti
    d_mem_suppFiltration zero_le_one hN y
  change L.Cell N → M at x
  have h₁ : (p : ℤ) + 1 + q = (N + 1 : ℕ) := by exact_mod_cast hN'
  have hx' := mem_natZ_one_transferCochain h hx
  have e₁ := CochainFiltration.page_d_natClass suppFiltration_anti d_mem_suppFiltration zero_le_one
    hN h₁ ⟨x, hx⟩
  have e₂ := CochainFiltration.page_d_natClass suppFiltration_anti d_mem_suppFiltration zero_le_one
    hN h₁ ⟨_, hx'⟩
  refine ((congrArg _ (firstEntryEquiv_firstClass h hN x hx)).trans e₂).trans
    (Eq.trans ?_ (congrArg (firstEntryEquiv R M h' hN') e₁).symm)
  refine Eq.trans ?_ (firstEntryEquiv_firstClass h' hN' _
    (CochainFiltration.d_mem_natZ hx)).symm
  refine firstClass_congr hN' _ _ fun η hη => ?_
  have key : ∀ (y : L'.Cell (N + 1) → M) (z : L.Cell (N + 1) → M),
      y = coboundary R L' M N (transferCochain R L L' M N x) → z = coboundary R L M N x →
        valueAt y η = valueAt (transferCochain R L L' M (N + 1) z) η := by
    rintro _ _ rfl rfl
    rw [valueAt_transferCochain _ (h' η hη.le).1, valueAt_coboundary, valueAt_coboundary]
    by_cases hL : η ∈ L
    · have hL' := (h' η hη.le).1 hL
      rw [cellCob_of_mem hL', cellCob_of_mem hL, totalCob_apply, totalCob_apply]
      refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => congrArg _ ?_
      exact valueAt_transferCochain x fun _ => L'.lower (eraseAt_le η v w) hL'
    · rw [cellCob_of_notMem hL, cellCob_of_notMem fun h'' => hL ((h' η hη.le).2 h'')]
  exact key _ _ (cochainComplex_d_apply _) (cochainComplex_d_apply _)

end Compare

section Cycle

variable {m : ℕ} [NeZero m] {n : ℕ} {R : Type} [CommRing R] {M : ModuleCat.{0} R} {p q N : ℕ}
  {ω : Fin n}

omit [NeZero m] in
theorem mem_cycleProper_iff_of_le {k : ℕ} (hk : k < m) (η : Fin m → Finset (Fin n))
    (h : #(supp η) ≤ k) : η ∈ cycleProper m n ↔ η ∈ cyclePlus m (Fin n) :=
  (mem_cyclePlus_iff_of_card (h.trans_lt hk)).symm

variable (R M p q N ω) in
/-- **The first page and arc pictures for `Hom₊(C_m, K_n)`**: for `p + 1 < m` the functions on the
arc pictures with `p + 1` vertices and `t` arcs, where `t (n - 2) = q`, are the elements of
`E₁^{p,q}`. -/
def fullFirstPageEquiv (hm : 3 ≤ m) (hn : 3 ≤ n) (hN : p + q = N) (hp : p + 1 < m) :
    arcCochains n R M (fun _ : ArcPicture m => True) p q ≃ₗ[R]
      ((suppSS R (cyclePlus m (Fin n)) M).spectralSequence.page 1).X ((p : ℤ), (q : ℤ)) :=
  (arcFirstPageEquiv R M p q N ω hm hn hN).trans
    (firstEntryEquiv (N := N) R M (mem_cycleProper_iff_of_le hp) (by exact_mod_cast hN))

/-- The element of `E₁^{p,q}` for a function `c` on the arc pictures is represented by the cochain
`∑ σ_V^S(c(S, V))`. -/
theorem fullFirstPageEquiv_apply (hm : 3 ≤ m) (hn : 3 ≤ n) (hN : p + q = N) (hp : p + 1 < m)
    (c : arcCochains n R M (fun _ : ArcPicture m => True) p q) :
    ∃ hx, fullFirstPageEquiv R M p q N ω hm hn hN hp c =
      firstClass (p := p) (q := q) (N := N) R (cyclePlus m (Fin n)) M (by exact_mod_cast hN)
        ⟨fun η => picSum M ω c.1 η.1, hx⟩ := by
  have h := mem_natZ_one_transferCochain (L' := cyclePlus m (Fin n))
    (mem_cycleProper_iff_of_le hp) (arcCells_mem_natZ (ω := ω) hm hn hN c)
  have h' : transferCochain R (cycleProper m n) (cyclePlus m (Fin n)) M N (arcCells R M p q N ω c) =
      fun η => picSum M ω c.1 η.1 := funext fun η => congrFun (valueAt_arcCells hn hN c) η.1
  refine ⟨h' ▸ h, ?_⟩
  refine (firstEntryEquiv_firstClass (mem_cycleProper_iff_of_le hp) (by exact_mod_cast hN) _
    (arcCells_mem_natZ (ω := ω) hm hn hN c)).trans ?_
  exact congrArg _ (Subtype.ext h')

/-- **The first differential for `Hom₊(C_m, K_n)` and arc pictures**: for `p + 2 < m` the
differential `d₁` corresponds to the coboundary on the functions on the arc pictures. -/
theorem d_fullFirstPageEquiv (hm : 3 ≤ m) (hn : 3 ≤ n) (hω : ω.val + 1 = n) (hN : p + q = N)
    (hN' : p + 1 + q = N + 1) (hp : p + 1 < m) (hp' : p + 1 + 1 < m)
    (c : arcCochains n R M (fun _ : ArcPicture m => True) p q) :
    ((suppSS R (cyclePlus m (Fin n)) M).spectralSequence.page 1).d ((p : ℤ), (q : ℤ))
        (((p + 1 : ℕ) : ℤ), (q : ℤ)) (fullFirstPageEquiv R M p q N ω hm hn hN hp c) =
      fullFirstPageEquiv R M (p + 1) q (N + 1) ω hm hn hN' hp'
        (arcCochainsD R M p q isUpClosed_true c) :=
  (d_firstEntryEquiv (mem_cycleProper_iff_of_le hp) (mem_cycleProper_iff_of_le hp') _
    (by exact_mod_cast hN') _).trans (congrArg _ (d_arcFirstPageEquiv hm hn hω hN hN' c))

end Cycle

end TopComb.JoinComplex
