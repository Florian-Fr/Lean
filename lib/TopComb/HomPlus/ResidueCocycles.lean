module

public import TopComb.HomPlus.ProperCohomology
public import TopComb.SpectralSequence.ReducedCells

/-!
# Cocycles of `Hom₊(C_m, K_n)` for `m` divisible by `3`

Let `m = 3 k` and let `X` be the complex of the cells of `Hom₊(C_m, K_n)` with proper support. The
group `H^{nk-1}(X)` comes from the entry of the second page that is given by the three arc pictures
whose vertices are the numbers that are not congruent to `r` modulo `3`, `r = 0, 1, 2`. The cochain
of such a picture is a multiple of the indicator function of one cell `η`, with `η v = [n] ∖ {ω}`,
`η (v+1) = {ω}` and `η (v+2) = ∅` for the vertices `v` in one residue class. This cell is not a
proper face of another cell of `Hom₊(C_m, K_n)`, so that the cochain is a cocycle of
`Hom₊(C_m, K_n)`.

* `JoinComplex.exists_sub_coboundary_mem`: cocycles in the steps of the filtration by the support.
* `JoinComplex.cellCob_picCochain_residuePicture`: the cochain of a picture given by a residue is a
  cocycle of `Hom₊(C_m, K_n)`.
* `JoinComplex.surjective_homologyToProper`: the restriction
  `H^{nk-1}(Hom₊(C_m, K_n)) → H^{nk-1}(X)` is surjective for `m = 3 k` and `n ≥ 4`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.6.2, the case
  `m = 3k` of the proof of Theorem 20.27, pp. 374–376.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory ComplexShape

namespace TopComb.JoinComplex

universe u

section Steps

variable {V W : Type u} [Fintype V] [LinearOrder V] [LinearOrder W] {R : Type u} [CommRing R]
  {L : JoinComplex V W} {M : ModuleCat.{u} R} {N : ℕ}

/-- If the entries `E₂^{p,N-p}` are zero for `a ≤ p < b`, then every cocycle in `F^a C^N` is
cohomologous to a cocycle in `F^b C^N`. -/
theorem exists_sub_coboundary_mem {a b : ℤ} (hab : a ≤ b) (h : ∀ p, a ≤ p → p < b →
      Subsingleton (((suppSS R L M).spectralSequence.page 2 zero_le_two).X (p, N - p)))
    {x : (cochainComplex R L M).X N} (hd : (cochainComplex R L M).d N (N + 1) x = 0)
    (hx : x ∈ suppFiltration R L M a N) :
    ∃ w, x - (cochainComplex R L M).d ((up ℕ).prev N) N w ∈ suppFiltration R L M b N := by
  induction b, hab using Int.leInduction with
  | base => exact ⟨0, by rwa [map_zero, sub_zero]⟩
  | succ b hab ih =>
    obtain ⟨w, hw⟩ := ih fun p hp hp' => h p hp (by lia)
    set y := x - (cochainComplex R L M).d ((up ℕ).prev N) N w with hy
    have hdy : (cochainComplex R L M).d N (N + 1) y = 0 := by
      rw [hy, map_sub, hd, zero_sub, neg_eq_zero]
      exact ConcreteCategory.congr_hom ((cochainComplex R L M).d_comp_d _ _ _) w
    have hyz : y ∈ CochainFiltration.natZ (suppFiltration R L M) 2 b N := by
      refine CochainFiltration.mem_natZ.2 ⟨hw, ?_⟩
      rw [hdy]
      exact zero_mem _
    have := h b hab (by lia)
    obtain ⟨w', -, hw'⟩ := (CochainFiltration.natClass_eq_zero_iff suppFiltration_anti
      d_mem_suppFiltration zero_le_two (show b + ((N : ℤ) - b) = N by ring) ⟨y, hyz⟩).1
        (Subsingleton.elim _ _)
    refine ⟨w + w', ?_⟩
    rw [map_add, ← sub_sub]
    exact hw'

end Steps

variable {m n k : ℕ} [NeZero m] {M : Type} [AddCommGroup M] {ω : Fin n}

/-- The cell of the picture given by a residue is not a proper face of a cell of
`Hom₊(C_m, K_n)`. -/
theorem eq_of_le_of_isPattern (hm : 3 ≤ m) (h3 : 3 ∣ m) (r : Fin 3)
    {θ η : Fin m → Finset (Fin n)} (hη : η ∈ cyclePlus m (Fin n)) (hle : θ ≤ η)
    (hS : supp θ = residueVerts m r)
    (hP : IsPattern (residueVerts m r) (leftEnds (residueVerts m r)) (fun _ => univ.erase ω) θ) :
    η = θ := by
  have hm2 : 2 ≤ m := by omega
  have hdis := (mem_cyclePlus hm2).1 hη
  have hθ : θ ∈ cyclePlus m (Fin n) := (cyclePlus m (Fin n)).lower hle hη
  -- the first vertices of the arcs
  have hl : ∀ v : Fin m, v.val % 3 = (r.val + 1) % 3 → v ∈ leftEnds (residueVerts m r) := by
    intro v hv
    have h₁ := val_add_one_mod hm2 h3 v
    have h₂ := val_add_one_mod hm2 h3 (v - 1)
    rw [sub_add_cancel] at h₂
    have := r.isLt
    exact mem_leftEnds.2 ⟨mem_residueVerts.2 (by omega), fun h => mem_residueVerts.1 h (by omega),
      mem_residueVerts.2 (by omega)⟩
  -- the second vertices of the arcs
  have hr : ∀ v : Fin m, v.val % 3 = (r.val + 1) % 3 → θ (v + 1) = {ω} := by
    intro v hv
    have h₁ : (θ (v + 1)).Nonempty := by
      have h₂ : v + 1 ∈ supp θ := hS ▸ (mem_leftEnds.1 (hl v hv)).2.2
      exact mem_supp.1 h₂
    refine (subset_singleton_iff.1 fun w hw => ?_).resolve_left h₁.ne_empty
    rw [mem_singleton]
    by_contra hne
    refine disjoint_left.1 ((mem_cyclePlus hm2).1 hθ v) ?_ hw
    rw [hP.1 v (hl v hv)]
    exact mem_erase.2 ⟨hne, mem_univ _⟩
  refine le_antisymm (fun v w hw => ?_) hle
  have h₁ := val_add_one_mod hm2 h3 v
  have h₂ := val_add_one_mod hm2 h3 (v - 1)
  have h₃ := val_add_one_mod hm2 h3 (v - 1 - 1)
  rw [sub_add_cancel] at h₂ h₃
  have hr3 := r.isLt
  have hprev : ∀ u, u ∈ θ (v - 1) → w ≠ u := by
    rintro u hu rfl
    have := hdis (v - 1)
    rw [sub_add_cancel] at this
    exact disjoint_left.1 this (hle _ hu) hw
  have hnext : ∀ u, u ∈ θ (v + 1) → w ≠ u := by
    rintro u hu rfl
    exact disjoint_left.1 (hdis v) hw (hle _ hu)
  by_cases c₁ : v.val % 3 = (r.val + 1) % 3
  · rw [hP.1 v (hl v c₁)]
    exact mem_erase.2 ⟨hnext ω (by rw [hr v c₁]; exact mem_singleton_self _), mem_univ _⟩
  by_cases c₂ : v.val % 3 = (r.val + 2) % 3
  · have h := hr (v - 1) (by omega)
    rw [sub_add_cancel] at h
    rw [h, mem_singleton]
    by_contra hne
    exact hprev w (by rw [hP.1 _ (hl (v - 1) (by omega))]; exact mem_erase.2 ⟨hne, mem_univ _⟩) rfl
  · exfalso
    have h := hr (v - 1 - 1) (by omega)
    rw [sub_add_cancel] at h
    have hω : w ≠ ω := hprev ω (by rw [h]; exact mem_singleton_self _)
    exact hnext w (by rw [hP.1 _ (hl (v + 1) (by omega))]; exact mem_erase.2 ⟨hω, mem_univ _⟩) rfl

/-- **The cochain of a picture given by a residue is a cocycle of `Hom₊(C_m, K_n)`.** -/
theorem cellCob_picCochain_residuePicture (hm : 3 ≤ m) (h3 : 3 ∣ m) (r : Fin 3) (x : M) :
    cellCob (cyclePlus m (Fin n)) (picCochain ω (residuePicture hm h3 r) x) = 0 := by
  funext η
  by_cases hη : η ∈ cyclePlus m (Fin n)
  swap
  · exact cellCob_of_notMem hη _
  rw [cellCob_of_mem hη, totalCob_apply, Pi.zero_apply]
  refine sum_eq_zero fun v _ => sum_eq_zero fun w hw => ?_
  have h₀ : picCochain ω (residuePicture hm h3 r) x (eraseAt η v w) = 0 := by
    by_contra h
    have h₁ : eraseAt η v w ∈ cycleProper m n ∧ supp (eraseAt η v w) = residueVerts m r := by
      by_contra h'
      exact h (supported_picCochain ω (residuePicture hm h3 r) x _ h')
    have h₂ : IsPattern (residueVerts m r) (leftEnds (residueVerts m r))
        (fun _ => univ.erase ω) (eraseAt η v w) := by
      by_contra h'
      exact h (patternCochain_of_not _ h')
    have h₃ := congrFun (eq_of_le_of_isPattern hm h3 r hη (eraseAt_le η v w) h₁.2 h₂) v
    rw [eraseAt_self] at h₃
    exact notMem_erase w (η v) (h₃ ▸ hw)
  rw [h₀, smul_zero]

/-- A reduced cocycle of degree `(2k - 1, k (n - 2))` of the complex of arc pictures gives a cocycle
of `Hom₊(C_m, K_n)`, for `m = 3k`. -/
theorem cellCob_picSum_of_isReduced (hm : 3 ≤ m) (hn : 3 ≤ n) (hk : 3 * k = m) {p : ℕ}
    {z : ArcPicture m → M} (hz : HasArcDegree m n M p (k * (n - 2)) z) (hr : IsReduced z)
    (hd : arcD m n M z = 0) : cellCob (cyclePlus m (Fin n)) (picSum M ω z) = 0 := by
  have hreps : ∀ i : ArcPicture m, z i ≠ 0 → #i.reps = k := fun i hi => by
    have h : #i.reps * (n - 2) = k * (n - 2) := by
      by_contra h'
      exact hi (hz i fun h => h' h.2)
    exact Nat.eq_of_mul_eq_mul_right (by omega) h
  rw [picSum_apply, map_sum]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : z i = 0
  · rw [hi, map_zero, map_zero]
  have hf : i.IsFull := by
    by_contra h
    refine hi (hr.eq_zero_of_not_isFull (n := n) hm (by rw [hd]; exact isReduced_zero)
      (fun j hj => ?_) h)
    by_contra h'
    have := hreps j h'
    rw [hj, card_empty] at this
    omega
  obtain ⟨r, hr⟩ := hf.exists_eq_residuePicture hm (by rw [hreps i hi, hk])
  rw [hr]
  exact cellCob_picCochain_residuePicture hm _ r _

omit [NeZero m] in
/-- The position `(2k - 1, k (n - 2))` is the only one of a nonzero entry on its diagonal, for
`m = 3k` and `n ≥ 4`. -/
theorem IsTableEntry.eq_of_three_mul (hn : 4 ≤ n) (hk : 3 * k = m) (hk0 : 2 ≤ k) {x : ℤ}
    (h : IsTableEntry m n x ((2 * k - 1 + k * (n - 2) : ℕ) - x)) : x = 2 * k - 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hN : ((2 * k - 1 + k * (n + 4 - 2) : ℕ) : ℤ) = k * n + 4 * k - 1 := by
    rw [show n + 4 - 2 = n + 2 by omega, mul_add]
    zify [show 1 ≤ 2 * k by omega]
    ring
  rw [hN] at h
  rcases h with ⟨h, h'⟩ | ⟨t, ht, h, h'⟩
  · have : (0 : ℤ) ≤ k * n := by positivity
    lia
  · rw [show (t : ℤ) * ((n + 4 : ℕ) - 2) = t * n + 2 * t by push_cast; ring] at h
    rcases lt_or_ge t k with h₁ | h₁
    · have h₂ : ((t : ℤ) + 1) * n ≤ k * n :=
        mul_le_mul_of_nonneg_right (by lia) (by positivity)
      rw [add_one_mul] at h₂
      lia
    · lia

variable {R : Type} [CommRing R]

/-- **The restriction in the top degree**: for `m = 3k`, `k ≥ 2` and `n ≥ 4` the restriction
`H^{nk-1}(Hom₊(C_m, K_n); M) → H^{nk-1}(X; M)` to the complex `X` of the cells with proper support
is surjective. -/
theorem surjective_homologyToProper (M : ModuleCat.{0} R) (hn : 4 ≤ n) (hk : 3 * k = m)
    (hk0 : 2 ≤ k) {N : ℕ} (hN : N + 1 = n * k) :
    Function.Surjective (homologyToProper R (cyclePlus m (Fin n)) M N) := by
  have hm : 4 ≤ m := by omega
  obtain rfl : N = 2 * k - 1 + k * (n - 2) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show n + 4 - 2 = n + 2 by omega, mul_add]
    rw [add_mul, mul_comm n k] at hN
    omega
  set p := 2 * k - 1 with hp
  set q := k * (n - 2) with hq
  let ω : Fin n := ⟨n - 1, by omega⟩
  have hω : ω.val + 1 = n := Nat.sub_add_cancel (by omega)
  let L := cyclePlus m (Fin n)
  let D := cochainComplex R (cycleProper m n) M
  have hzero : ∀ x : ℤ, x ≠ p →
      Subsingleton (((suppSS R (cycleProper m n) M).spectralSequence.page 2 zero_le_two).X
        (x, (p + q : ℕ) - x)) := fun x hx =>
    subsingleton_page_two hm hn fun h => hx (by
      have := IsTableEntry.eq_of_three_mul hn hk hk0 h
      lia)
  intro y
  obtain ⟨⟨x, hx⟩, rfl⟩ := D.moduleCatKerHomologyClass_surjective (CochainComplex.next ℕ (p + q)) y
  -- a representative in the step with the number `p`
  obtain ⟨w₁, hw₁⟩ := exists_sub_coboundary_mem (R := R) (L := cycleProper m n) (M := M)
    (a := 0) (b := p) (by positivity) (fun x _ hx => hzero x hx.ne) hx
    (by rw [suppFiltration_eq_top le_rfl]; exact Submodule.mem_top)
  set x₁ : (cycleProper m n).Cell (p + q) → M := x - D.d ((up ℕ).prev (p + q)) (p + q) w₁ with hx₁
  have hdd : ∀ w, D.d (p + q) (p + q + 1) (D.d ((up ℕ).prev (p + q)) (p + q) w) = 0 := fun w =>
    ConcreteCategory.congr_hom (D.d_comp_d _ _ _) w
  have hd₁ : D.d (p + q) (p + q + 1) x₁ = 0 := by
    refine (map_sub (D.d (p + q) (p + q + 1)).hom _ _).trans ?_
    exact (congrArg₂ _ hx (hdd w₁)).trans (sub_zero _)
  have hz₁ : x₁ ∈ CochainFiltration.natZ (suppFiltration R (cycleProper m n) M) 2 p (p + q) :=
    CochainFiltration.mem_natZ.2 ⟨hw₁, by rw [hd₁]; exact zero_mem _⟩
  obtain ⟨c, hc, hcd, hxc⟩ := exists_levelCohomologous_of_mem_natZ (ω := ω) (by omega) (by omega)
    hω hz₁
  obtain ⟨b, z, hb, hz, hzr, hzd, hcz⟩ := exists_isReduced (by omega) (by omega) hc hcd
  -- the cocycle of the larger complex
  have hg := cellCob_picSum_of_isReduced (ω := ω) (by omega) (by omega) hk hz hzr hzd
  have hg₀ : ∀ η, ¬ (η ∈ cycleProper m n ∧ size η = p + q + 1) → picSum M ω z η = 0 := by
    intro η hη
    by_cases h : η ∈ cycleProper m n
    · exact hz.size_eq (by omega) fun h' => hη ⟨h, h'⟩
    · exact hz.hasLevel η fun h' => h h'.1
  let G : L.Cell (p + q) → M := fun η => picSum M ω z η.1
  have hG : valueAt G = picSum M ω z :=
    valueAt_comp_val fun η hη => hg₀ η fun h => hη ⟨h.1.1, h.2⟩
  have hdG : (cochainComplex R L M).d (p + q) (p + q + 1) G = 0 := by
    rw [cochainComplex_d_apply]
    have h := valueAt_coboundary (R := R) (L := L) (M := M) G
    rw [hG, hg] at h
    exact funext fun η => (valueAt_coe _ η).symm.trans (congrFun h η.1)
  let x₂ : (cycleProper m n).Cell (p + q) → M := fun η => picSum M ω z η.1
  have hx₂ : valueAt x₂ = picSum M ω z := valueAt_comp_val hg₀
  let ρ := restrictMap R M (properCells_le (L := L))
  have hρ : ρ.f (p + q) G = x₂ := funext fun η => restrictMap_f_apply _ G η
  have hd₂ : D.d (p + q) (p + q + 1) x₂ = 0 :=
    hρ ▸ ρ.d_apply_eq_zero_of_d_apply_eq_zero _ _ G hdG
  have hz₂ : x₂ ∈ CochainFiltration.natZ (suppFiltration R (cycleProper m n) M) 2 p (p + q) := by
    refine CochainFiltration.mem_natZ.2 ⟨mem_suppFiltration_iff.2 fun η hη => ?_,
      by rw [hd₂]; exact zero_mem _⟩
    rw [hx₂]
    exact hz.hasLevel η fun h => by have := h.2; omega
  -- the difference
  have h₃ : LevelCohomologous (cycleProper m n) (p + 1) (level (p + 1) (valueAt (x₁ - x₂)))
      (picSum M ω (arcD m n M b)) := by
    have h₄ : valueAt (x₁ - x₂) = valueAt x₁ + valueAt ((-1 : R) • x₂) := by
      rw [show x₁ - x₂ = x₁ + (-1 : R) • x₂ by rw [neg_one_smul, sub_eq_add_neg]]
      exact funext (valueAt_add x₁ _)
    have h₅ : valueAt ((-1 : R) • x₂) = -picSum M ω z := by
      rw [← hx₂]
      exact funext fun η => (valueAt_smul _ _ _).trans (neg_one_smul R _)
    rw [h₄, h₅, map_add, map_neg, hz.hasLevel.level_eq, ← hcz, map_sub, sub_eq_add_neg]
    exact hxc.add ⟨0, hasLevel_zero, by rw [map_zero, map_zero, add_zero]⟩
  have hz₃ := sub_mem hz₁ hz₂
  have hcb : HasArcDegree m n M p q (arcD m n M b) := fun i hi => by
    rw [← hcz, Pi.sub_apply, hc i hi, hz i hi, sub_zero]
  have h₀ := (secondClass_eq_zero_iff_arcD (ω := ω) (by omega) (by omega) hω hcb
    (Nat.cast_add p q).symm (x₁ - x₂) hz₃ h₃).2 ⟨b, hb, rfl⟩
  obtain ⟨w₂, -, hw₂⟩ := (CochainFiltration.natClass_eq_zero_iff suppFiltration_anti
      d_mem_suppFiltration zero_le_two (Nat.cast_add p q).symm ⟨x₁ - x₂, hz₃⟩).1 h₀
  have hd₃ : D.d (p + q) (p + q + 1)
      ((show D.X (p + q) from x₁ - x₂) - D.d ((up ℕ).prev (p + q)) (p + q) w₂) = 0 := by
    refine (map_sub (D.d (p + q) (p + q + 1)).hom _ _).trans ?_
    refine (congrArg₂ _ (map_sub (D.d (p + q) (p + q + 1)).hom _ _) (hdd w₂)).trans ?_
    refine (sub_zero _).trans ((congrArg₂ _ hd₁ hd₂).trans (sub_zero _))
  obtain ⟨w₃, hw₃⟩ := exists_sub_coboundary_mem (R := R) (L := cycleProper m n) (M := M)
    (a := p + 1) (b := max (p + 1) m) (le_max_left _ _)
    (fun x hx _ => hzero x (by lia)) hd₃ hw₂
  rw [suppFiltration_eq_bot (by rw [Fintype.card_fin]; exact le_max_right _ _),
    Submodule.mem_bot] at hw₃
  refine ⟨(cochainComplex R L M).moduleCatKerHomologyClass (CochainComplex.next ℕ (p + q))
    ⟨G, hdG⟩, ?_⟩
  refine (HomologicalComplex.homologyMap_moduleCatKerHomologyClass _ ρ _).trans ?_
  refine (sub_eq_zero.1 ?_).symm
  rw [← map_sub]
  refine (kerHomologyClass_eq_zero_iff D rfl _ _).2 ⟨w₁ + w₂ + w₃, ?_⟩
  refine (map_add _ _ _).trans ((congrArg (· + _) (map_add _ _ _)).trans ?_)
  have key : ∀ a₁ a₂ a₃ x y : D.X (p + q), x - a₁ - y - a₂ - a₃ = 0 →
      a₁ + a₂ + a₃ = x - y := fun a₁ a₂ a₃ x y h => by
    rw [← sub_eq_zero, ← neg_eq_zero, ← h]
    abel
  refine (key _ _ _ x x₂ hw₃).trans (congrArg (x - ·) hρ.symm)

end TopComb.JoinComplex
