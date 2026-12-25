module

public import TopComb.TransformationGroups.InvolutionOrder.ArcsLagrangian

@[expose] public section

/-!
# Arcs of the circle, and the monodromy of a phased space

For real `a ≤ b` let `TopComb.circleArc a b` be the image of `[a, b]` under `u ↦ eⁱᵘ`. The arcs
`[a, a + π]`, `[a + π, a + 2π]` cover the circle and meet in the points `eⁱᵃ` and `eⁱ⁽ᵃ⁺ᵖⁱ⁾`. With
these arcs the results on extendable classes take the form
`TopComb.PhasedCollar.subsingleton_page_of_arcs`: the restrictions of `Ȟᵐ(S_{[a, b]})` to all pages
over `[a, b]`, `b < a + 2π`, are assumed to be bijective, and the monodromy and the pairing are
read off from the two half circles.

`TopComb.PhasedSpace.pullClass_monodromy` compares the monodromy with a map `ψ : X_s → X_s` that is
the end of a deformation of `X_s` once around the circle: if `x|_t = y|_t`, then
`ψ^*(y|_s) = x|_s`. `TopComb.PhasedSpace.bijective_restrictSector` is a criterion for the
restriction between two sectors to be bijective.
-/

noncomputable section

open Set CategoryTheory Topology TopologicalSpace Module TauCeti

namespace TopComb

/-- **The arc** `{eⁱᵘ : a ≤ u ≤ b}` of the circle. -/
def circleArc (a b : ℝ) : Set Circle :=
  Circle.exp '' Icc a b

theorem isClosed_circleArc (a b : ℝ) : IsClosed (circleArc a b) :=
  (isCompact_Icc.image Circle.exp.continuous).isClosed

theorem singleton_subset_circleArc {a b u : ℝ} (hu : u ∈ Icc a b) :
    {Circle.exp u} ⊆ circleArc a b :=
  singleton_subset_iff.2 (mem_image_of_mem _ hu)

theorem singleton_subset_circleArc_add {a b : ℝ} (hb : b ≤ a + 2 * Real.pi) :
    {Circle.exp a} ⊆ circleArc b (a + 2 * Real.pi) := by
  rw [← Circle.exp_add_two_pi]
  exact singleton_subset_circleArc ⟨hb, le_rfl⟩

/-- Two arcs that together have length `2π` cover the circle. -/
theorem circleArc_union (a b : ℝ) :
    circleArc a b ∪ circleArc b (a + 2 * Real.pi) = univ := by
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨u, rfl⟩ := Circle.exp_surjective z
  obtain ⟨v, hv, h⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos u a
  rw [h]
  rcases le_total v b with hvb | hvb
  · exact Or.inl ⟨v, ⟨hv.1, hvb⟩, rfl⟩
  · exact Or.inr ⟨v, ⟨hvb, hv.2.le⟩, rfl⟩

/-- Points of the circle with angles in a half-open interval of length `2π`. -/
theorem circleExp_injOn {a u v : ℝ} (hu : u ∈ Ico a (a + 2 * Real.pi))
    (hv : v ∈ Ico a (a + 2 * Real.pi)) (h : Circle.exp u = Circle.exp v) : u = v := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
  have hp := Real.two_pi_pos
  have h₁ : (n : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [hu.2, hv.1]
  have h₂ : (-1 : ℝ) * (2 * Real.pi) < n * (2 * Real.pi) := by linarith [hu.1, hv.2]
  have h₃ : n < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h₁ hp.le
  have h₄ : -1 < n := by exact_mod_cast lt_of_mul_lt_mul_right h₂ hp.le
  obtain rfl : n = 0 := by omega
  simpa using hn

/-- Two arcs that together have length `2π` meet in their end points. -/
theorem circleArc_inter {a b : ℝ} (hab : a ≤ b) (hb : b < a + 2 * Real.pi) :
    circleArc a b ∩ circleArc b (a + 2 * Real.pi) = {Circle.exp a, Circle.exp b} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨u, hu, rfl⟩, ⟨v, hv, h⟩⟩
    rcases hv.2.eq_or_lt with rfl | hv'
    · left
      rw [← h, Circle.exp_add_two_pi]
    · have := circleExp_injOn ⟨hab.trans hv.1, hv'⟩ ⟨hu.1, hu.2.trans_lt hb⟩ h
      subst this
      exact Or.inr (congrArg _ (le_antisymm hu.2 hv.1))
  · rintro _ (rfl | rfl)
    · exact ⟨singleton_subset_circleArc ⟨le_rfl, hab⟩ rfl, singleton_subset_circleArc_add hb.le rfl⟩
    · exact ⟨singleton_subset_circleArc ⟨hab, le_rfl⟩ rfl,
        singleton_subset_circleArc ⟨le_rfl, hb.le⟩ rfl⟩

theorem circleExp_notMem_circleArc {a b u : ℝ} (hab : a ≤ b) (hu : b < u)
    (hu' : u < a + 2 * Real.pi) : Circle.exp u ∉ circleArc a b := by
  rintro ⟨v, hv, h⟩
  have := circleExp_injOn ⟨hv.1, (hv.2.trans_lt hu).trans hu'⟩ ⟨(hab.trans_lt hu).le, hu'⟩ h
  exact absurd (this ▸ hv.2) (not_le.2 hu)

namespace PhasedSpace

variable {X : Type} [TopologicalSpace X] {P : PhasedSpace X} {k : Type} [Field k] {m : ℕ}
  [T2Space X] [CompactSpace X] {B B' I J : Set Circle}

omit [T2Space X] in
theorem compactSpace_sector (hB : IsClosed B) : CompactSpace (P.sector B) :=
  (isClosed_sector (P := P) hB).isClosedEmbedding_subtypeVal.compactSpace

/-- The inclusion of a sector in a larger sector. -/
abbrev inclusionSector (P : PhasedSpace X) (h : B ⊆ B') : C(P.sector B, P.sector B') :=
  ⟨Set.inclusion (sector_mono h), continuous_inclusion _⟩

/-- **A criterion for bijective restrictions**: if the inclusion `X_B → X_{B'}` of closed sectors
has a homotopy inverse, then `Ȟᵐ(X_{B'}; k) → Ȟᵐ(X_B; k)` is bijective. -/
theorem bijective_restrictSector (hB : IsClosed B) (hB' : IsClosed B') (h : B ⊆ B')
    (r : C(P.sector B', P.sector B))
    (h₁ : (r.comp (P.inclusionSector h)).Homotopic (.id _))
    (h₂ : ((P.inclusionSector h).comp r).Homotopic (.id _)) :
    Function.Bijective (P.restrictSector k m h) := by
  have := compactSpace_sector (P := P) hB
  have := compactSpace_sector (P := P) hB'
  refine Function.bijective_iff_has_inverse.2 ⟨pullClass k m r, fun x => ?_, fun x => ?_⟩
  · exact (pullClass_pullClass (fun _ => rfl) x).trans
      ((pullClass_eq_of_homotopic h₂ x).trans (pullClass_eq_self (fun _ => rfl) x))
  · exact (pullClass_pullClass (fun _ => rfl) x).trans
      ((pullClass_eq_of_homotopic h₁ x).trans (pullClass_eq_self (fun _ => rfl) x))

/-- **The monodromy**: let `g : X_s → X_t` be homotopic in `X_I` to the inclusion of `X_s`, and in
`X_J` to a map `ψ : X_s → X_s`. If `x ∈ Ȟᵐ(X_I)` and `y ∈ Ȟᵐ(X_J)` agree on `X_t`, then
`ψ^*(y|_s) = x|_s`. For a flow on `X` that turns the phase, `g` and `ψ` are given by the times at
which the flow carries `X_s` to `X_t` and back to `X_s`. -/
theorem pullClass_monodromy {s t : Circle} (hsI : {s} ⊆ I) (hsJ : {s} ⊆ J) (htI : {t} ⊆ I)
    (htJ : {t} ⊆ J) (g : C(P.sector {s}, P.sector {t})) (ψ : C(P.sector {s}, P.sector {s}))
    (h₁ : ((P.inclusionSector htI).comp g).Homotopic (P.inclusionSector hsI))
    (h₂ : ((P.inclusionSector htJ).comp g).Homotopic ((P.inclusionSector hsJ).comp ψ))
    {x : FieldCohomology k m (P.sector I)} {y : FieldCohomology k m (P.sector J)}
    (hxy : P.restrictSector k m htI x = P.restrictSector k m htJ y) :
    pullClass k m ψ (P.restrictSector k m hsJ y) = P.restrictSector k m hsI x := by
  have := compactSpace_sector (P := P) (isClosed_singleton (x := s))
  have e₁ := (pullClass_pullClass (f := g) (g := P.inclusionSector htI) (fun _ => rfl) x).trans
    (pullClass_eq_of_homotopic h₁ x)
  have e₂ := (pullClass_pullClass (f := g) (g := P.inclusionSector htJ) (fun _ => rfl) y).trans
    (pullClass_eq_of_homotopic h₂ y)
  exact (pullClass_pullClass (f := ψ) (g := P.inclusionSector hsJ) (fun _ => rfl) y).trans
    (e₂.symm.trans ((congrArg (pullClass k m g) hxy).symm.trans e₁))

end PhasedSpace

namespace PhasedCollar

variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y] {P : PhasedSpace S}
  {Q : PhasedSpace Y} (c : PhasedCollar P Q) {k : Type} [Field k] {m : ℕ}
  [T2Space Y] [CompactSpace Y] [T2Space S] [CompactSpace S]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology c.interior] [ChartedSpace E c.interior]
  (o : HomologicalOrientation c.interior E (m + 1 + 1 + m)) (hE : finrank ℝ E = m + 1 + 1 + m)

theorem pi_lt_add_two_pi (a : ℝ) : a + Real.pi < a + 2 * Real.pi := by
  linarith [Real.pi_pos]

/-- The arc `[a + π/2, a + 2π]` contains `a + π`. -/
theorem singleton_subset_pushArc (a : ℝ) :
    {Circle.exp (a + Real.pi)} ⊆ circleArc (a + Real.pi / 2) (a + 2 * Real.pi) :=
  singleton_subset_circleArc ⟨by linarith [Real.pi_pos], (pi_lt_add_two_pi a).le⟩

variable [LinearOrder k] [IsStrictOrderedRing k] {V : Type*} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {ι : Type*} [Fintype ι] (a : ℝ)
  (Θ : FieldCohomology k m (P.sector {Circle.exp a}) ≃ₗ[k] (ι → V))

include o hE in
/-- **Fillings of a phased space with irreducible monodromy, for arcs**: let `Y` be a compact phased
space with binding `F` and a collar with boundary `S`, whose interior is an oriented manifold of
dimension `2m + 2`, with `Ȟᵐ(F) = Ȟᵐ⁺¹(Y) = Ȟ²ᵐ⁺¹(Y) = 0`, and let the page of `Y` over `a + π` have
a push off the binding. Suppose that `Ȟᵐ(S_{[b, b']}) → Ȟᵐ(S_u)` is bijective for `b ≤ u ≤ b'`,
`b' < b + 2π`.

Let `h` be an endomorphism of finite order of a finite-dimensional vector space `V` over the ordered
field `k` without invariant subspaces other than `0` and `V`, and `β ≠ 0` an `h`-invariant bilinear
form. Let `Θ : Ȟᵐ(S_a) ≅ V × ⋯ × V`. If for `x ∈ Ȟᵐ(S_{[a, a + π]})`,
`y ∈ Ȟᵐ(S_{[a + π, a + 2π]})` one has `Θ(y|_a) = (h × ⋯ × h) Θ(x|_a)` whenever `x` and `y` agree on
the page over `a + π`, and `ev(δ(x ∪ y)) = ∑ β(Θ(x|_a)ᵢ, Θ(y|_a)ᵢ)` for a linear form `ev` on
`Ȟ²ᵐ⁺¹(S)`, then `Ȟᵐ(S_a) = 0`. -/
theorem subsingleton_page_of_arcs
    (p : c.Push (Circle.exp (a + Real.pi)) (circleArc (a + Real.pi / 2) (a + 2 * Real.pi))
      (singleton_subset_pushArc a))
    (hF : Subsingleton (FieldCohomology k m Q.binding))
    (hY : Subsingleton (FieldCohomology k (m + 1) Y))
    (hY' : Subsingleton (FieldCohomology k (m + m + 1) Y))
    (hres : ∀ (b b' u : ℝ) (hu : u ∈ Icc b b'), b' < b + 2 * Real.pi →
      Function.Bijective (P.restrictSector k m (singleton_subset_circleArc hu)))
    {h : V →ₗ[k] V} {N : ℕ} (hN : 0 < N) (hh : h ^ N = 1)
    (hirr : ∀ W : Submodule k V, (∀ x ∈ W, h x ∈ W) → W = ⊥ ∨ W = ⊤) {β : V →ₗ[k] V →ₗ[k] k}
    (hβ : ∀ x y, β (h x) (h y) = β x y) (hβ₀ : β ≠ 0)
    (hmon : ∀ (x : FieldCohomology k m (P.sector (circleArc a (a + Real.pi))))
      (y : FieldCohomology k m (P.sector (circleArc (a + Real.pi) (a + 2 * Real.pi)))),
      P.restrictSector k m (singleton_subset_circleArc
          (right_mem_Icc.2 (le_add_of_nonneg_right Real.pi_pos.le))) x =
        P.restrictSector k m (singleton_subset_circleArc
          (left_mem_Icc.2 (pi_lt_add_two_pi a).le)) y →
        ∀ i, Θ (P.restrictSector k m
            (singleton_subset_circleArc_add (pi_lt_add_two_pi a).le) y) i =
          h (Θ (P.restrictSector k m (singleton_subset_circleArc
            (left_mem_Icc.2 (le_add_of_nonneg_right Real.pi_pos.le))) x) i))
    (ev : FieldCohomology k (m + m + 1) S →ₗ[k] k)
    (hpair : ∀ (x : FieldCohomology k m (P.sector (circleArc a (a + Real.pi))))
      (y : FieldCohomology k m (P.sector (circleArc (a + Real.pi) (a + 2 * Real.pi)))),
      ev (P.pairing k m (isClosed_circleArc _ _) (isClosed_circleArc _ _)
        (circleArc_union a (a + Real.pi)) x y) =
        ∑ i, β (Θ (P.restrictSector k m (singleton_subset_circleArc
            (left_mem_Icc.2 (le_add_of_nonneg_right Real.pi_pos.le))) x) i)
          (Θ (P.restrictSector k m
            (singleton_subset_circleArc_add (pi_lt_add_two_pi a).le) y) i)) :
    Subsingleton (FieldCohomology k m (P.sector {Circle.exp a})) := by
  have hp := Real.pi_pos
  have hres' : ∀ {b b' : ℝ} {z : Circle} (hz : {z} ⊆ circleArc b b'), b' < b + 2 * Real.pi →
      Function.Bijective (P.restrictSector k m hz) := by
    intro b b' z hz hb
    obtain ⟨u, hu, rfl⟩ := hz rfl
    exact hres b b' u hu hb
  have hst : Circle.exp a ≠ Circle.exp (a + Real.pi) := fun h => by
    have := circleExp_injOn (a := a) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ h
    linarith
  exact c.subsingleton_page o hE hst (isClosed_circleArc _ _) (isClosed_circleArc _ _)
    (circleArc_union a (a + Real.pi)) (circleArc_inter (by linarith) (by linarith))
    (singleton_subset_circleArc ⟨le_rfl, by linarith⟩)
    (singleton_subset_circleArc_add (by linarith))
    (singleton_subset_circleArc ⟨by linarith, le_rfl⟩)
    (singleton_subset_circleArc ⟨le_rfl, by linarith⟩)
    (isClosed_circleArc a (a + Real.pi / 2)) (circleArc_union a (a + Real.pi / 2))
    (singleton_subset_circleArc ⟨le_rfl, by linarith⟩)
    (circleExp_notMem_circleArc (by linarith) (by linarith) (by linarith))
    (singleton_subset_pushArc a) Θ p hF hY hY' (hres' _ (by linarith))
    (hres' _ (by linarith)).1 (hres' _ (by linarith)).1 (hres' _ (by linarith)).1
    (hres' _ (by linarith)).1 (hres' _ (by linarith)).2 hN hh hirr hβ hβ₀ hmon ev hpair

end PhasedCollar

end TopComb
