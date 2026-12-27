module

public import TopComb.EquivariantGoreskyMacPherson.InducedFormula
public import TopComb.Nerve.Gluing

/-!
# The equivariant formula of Goresky and MacPherson in all degrees

Let a group `G` act linearly on `V` and permute the subspaces of a `c`-arrangement `A`, `c ≥ 2`, and
let `R` be a commutative ring. For all degrees `i ≥ 1` the cohomology of the complement `M` is

`H^i(M; R) ≅ ⨁_x Ind (det (V ⧸ W x) ⊗ H̃_{codim (W x) - i - 2}(Δ(x, ⊤); R))`,

where `x` runs over representatives of all orbits of elements `x < ⊤`, and the action of `G` on
`H⁰(M; R)` is trivial. Only the elements with `codim (W x) = c r` for `(c - 1) r = i` have a
contribution, so this follows from the formula in
`TopComb.FlatSystem.Symmetry.exists_sum_ind_equiv`.

* `TopComb.FlatSystem.Symmetry.exists_sum_ind_equiv_proper`: the formula.
* `TopComb.FlatSystem.Symmetry.cohomologyRep_zero`: the action in degree `0`.

## References

* P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*,
  J. Topology 8 (2015), 414–456, arXiv:1207.2852, Section 2.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology TopologicalSpace SSet Module TauCeti Representation MulAction
open TopComb.PolyhedralProducts TopComb.MomentAngleRing TopComb.ConfigurationCohomology
open TopComb.PartitionRep

namespace TopComb

namespace EquivariantGM

/-- An internal direct sum remains an internal direct sum if zero submodules are added. -/
theorem isInternal_of_eq_bot {R M I J : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [DecidableEq I] [DecidableEq J] {f : I → J} {N : J → Submodule R M}
    (h₀ : ∀ j, j ∉ range f → N j = ⊥) (h : DirectSum.IsInternal fun i => N (f i)) :
    DirectSum.IsInternal N := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h ⊢
  refine ⟨fun j => ?_, eq_top_iff.2 (h.2.symm.le.trans (iSup_le fun i => le_iSup N (f i)))⟩
  by_cases hj : j ∈ range f
  · obtain ⟨i, rfl⟩ := hj
    refine (h.1 i).mono_right (iSup₂_le fun k hk => ?_)
    by_cases hk' : k ∈ range f
    · obtain ⟨i', rfl⟩ := hk'
      exact le_iSup₂_of_le i' (fun h' => hk (congrArg f h')) le_rfl
    · rw [h₀ k hk']
      exact bot_le
  · rw [h₀ j hj]
    exact disjoint_bot_left

/-- If `A ⊕ R` is isomorphic to `R`, then `A` is zero. -/
theorem subsingleton_of_prod_equiv {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]
    (e : (A × R) ≃ₗ[R] (Fin 0 → R) × R) : Subsingleton A := by
  let f : R →ₗ[R] R := LinearMap.snd R A R ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.inr R (Fin 0 → R) R
  have hr : Function.Surjective (LinearMap.inr R (Fin 0 → R) R) := fun z =>
    ⟨z.2, Prod.ext (Subsingleton.elim _ _) rfl⟩
  have hf : Function.Surjective f :=
    (Function.Surjective.comp (g := Prod.snd) Prod.snd_surjective e.symm.surjective).comp hr
  have hi := OrzechProperty.injective_of_surjective_endomorphism f hf
  refine ⟨fun a b => ?_⟩
  obtain ⟨s, hs⟩ := hr (e (a, 0))
  obtain ⟨t, ht⟩ := hr (e (b, 0))
  have h₁ : ∀ (a : A) s, LinearMap.inr R (Fin 0 → R) R s = e (a, 0) → f s = 0 := fun a s hs => by
    change (e.symm (LinearMap.inr R (Fin 0 → R) R s)).2 = 0
    rw [hs, e.symm_apply_apply]
  have h₂ : s = t := hi ((h₁ a s hs).trans (h₁ b t ht).symm)
  rw [← h₂] at ht
  exact congrArg Prod.fst (e.injective (hs.symm.trans ht))

/-- The reduced homology of the upper intervals with coefficients in a commutative ring vanishes in
the degrees different from `r - 2`. -/
theorem subsingleton_upperInterval_homology {L : Type} [Lattice L] [BoundedOrder L] [Finite L]
    [IsCoatomistic L] [IsLowerModularLattice L] (R : Type) [CommRing R] {x : L} (hx : x < ⊤) {r : ℕ}
    (hr : Order.height (OrderDual.toDual x) = r) {d : ℤ} (hd : d ≠ r - 2) :
    Subsingleton (augCellHomology R R (nerve (Ioo x ⊤)) d) := by
  classical
  have := Fintype.ofFinite Lᵒᵈ
  let _ : LocallyFiniteOrder Lᵒᵈ := Fintype.toLocallyFiniteOrder
  have hx' : OrderDual.toDual x ≠ ⊥ := fun h => hx.ne (congrArg OrderDual.ofDual h)
  obtain ⟨e₁⟩ := nonempty_augCellHomology_Ioo_prod_equiv R hx' hr d
  obtain ⟨e₂⟩ := nonempty_augCellHomology_prod_equiv_dual R R (Ioo x ⊤) d
  let e₃ := augCellHomologyNerveEquiv R R (upperIntervalDual x) d
  rw [ite_eq_right hd] at e₁
  exact subsingleton_of_prod_equiv
    (e₂.trans ((e₃.prodCongr (LinearEquiv.refl R R)).trans e₁))

end EquivariantGM

namespace FlatSystem.Symmetry

open EquivariantGM

variable {L V : Type} [Lattice L] [BoundedOrder L] [Fintype L] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] {A : FlatSystem L V} {G : Type} [Group G]
  (σ : A.Symmetry G) (R : Type) [CommRing R] {c : ℕ} [IsCoatomistic L]

/-- **The equivariant formula of Goresky and MacPherson for `c`-arrangements, in all degrees
`i ≥ 1`.** Let a group `G` act linearly on `V` and permute the subspaces of a `c`-arrangement,
`c ≥ 2`, and let `R` be a commutative ring. The representation of `G` on `H^i(M; R)` is the direct
sum of the representations that are induced from the stabilizers of the elements `x < ⊤`, one for
every orbit. The representation of the stabilizer of `x` is the reduced homology of the order
complex of the open interval `(x, ⊤)` in degree `codim (W x) - i - 2`, multiplied with the sign of
the determinant on the normal space `V ⧸ W x`. -/
theorem exists_sum_ind_equiv_proper (h : A.IsCArrangement c) (htop : A.space ⊤ = ⊤) (hc : 2 ≤ c)
    {i : ℕ} (hi : i ≠ 0) [DecidableEq (orbitRel.Quotient G (σ.Flats (Ioi 0)))] :
    ∃ e : (DirectSum (orbitRel.Quotient G (σ.Flats (Ioi 0))) fun ω =>
        IndV (stabilizer G (PermutedProjections.orbitRep ω)).subtype
          (characterTwist (σ.normalSign (PermutedProjections.orbitRep ω))
            (σ.intervalRep R (PermutedProjections.orbitRep ω)
              (A.codim (PermutedProjections.orbitRep ω).point - i - 2 : ℤ)))) ≃ₗ[R]
        CohomologyGroup R (TopCat.of (A.upperOpen ⊥)) i,
      ∀ g z, e (Representation.directSum (fun ω : orbitRel.Quotient G (σ.Flats (Ioi 0)) =>
        ind (stabilizer G (PermutedProjections.orbitRep ω)).subtype
          (characterTwist (σ.normalSign (PermutedProjections.orbitRep ω))
            (σ.intervalRep R (PermutedProjections.orbitRep ω)
              (A.codim (PermutedProjections.orbitRep ω).point - i - 2 : ℤ)))) g z) =
          σ.cohomologyRep R i g (e z) := by
  classical
  let P : ℕ → Prop := fun k => ∃ r, k = c * r ∧ i + r = c * r
  let N : σ.Flats (Ioi 0) → Submodule R (CohomologyGroup R (TopCat.of (A.upperOpen ⊥)) i) :=
    fun x => if P (A.codim x.point) then summand R A i x.point else ⊥
  have hN₁ : ∀ x, P (A.codim x.point) → N x = summand R A i x.point := fun x hx => ite_eq_left hx
  have hN₂ : ∀ x, ¬ P (A.codim x.point) → N x = ⊥ := fun x hx => ite_eq_right hx
  have hE : ∀ x : σ.Flats (Ioi 0), ∃ E : augCellHomology R R (nerve (Ioo x.point ⊤))
      (A.codim x.point - i - 2 : ℤ) ≃ₗ[R] N x, ∀ (s : stabilizer G x) u,
        σ.cohomologyRep R i s.1 (E u).1 = (E (characterTwist (σ.normalSign x)
          (σ.intervalRep R x (A.codim x.point - i - 2 : ℤ)) s u)).1 := fun x => by
    by_cases hx : P (A.codim x.point)
    · obtain ⟨r, hr, hi'⟩ := hx
      rw [hN₁ x ⟨r, hr, hi'⟩]
      refine σ.exists_summandEquiv R h htop hc hi' ?_ x hr ?_
      · rcases Nat.eq_zero_or_pos r with rfl | hr'
        · exact absurd hi' (by simpa using hi)
        · exact hr'
      · rw [hr, ← hi']
        push_cast
        ring
    · have := h.isLowerModularLattice
      obtain ⟨r, h₁, h₂⟩ := h.exists_height htop x.point
      have hxt : x.point < ⊤ := lt_top_iff_ne_top.2 fun h' => by
        have h₃ : 0 < A.codim x.point := x.codim_point
        rw [h', codim, htop, finrank_top, Nat.sub_self] at h₃
        exact absurd h₃ (lt_irrefl 0)
      have h₃ := subsingleton_upperInterval_homology R hxt h₁
        (d := (A.codim x.point - i - 2 : ℤ)) fun h' => hx ⟨r, h₂, by
          rw [h₂] at h'
          push_cast at h'
          zify
          linarith⟩
      have h₄ : Subsingleton (N x) := by
        rw [hN₂ x hx]
        infer_instance
      refine ⟨LinearEquiv.ofSubsingleton _ _, fun s u => ?_⟩
      have h₅ : ∀ z : N x, z.1 = 0 := fun z => congrArg Subtype.val (Subsingleton.elim z 0)
      rw [h₅, h₅, map_zero]
  choose E hE using hE
  have hperm : ∀ g x, (N x).map (σ.cohomologyRep R i g) ≤ N (g • x) := fun g x => by
    have h₁ : A.codim (g • x).point = A.codim x.point := σ.codim_order g x.point
    by_cases hx : P (A.codim x.point)
    · rw [hN₁ x hx, hN₁ (g • x) (h₁.symm ▸ hx)]
      exact σ.map_cohomologyRep_le R i g x.point
    · rw [hN₂ x hx, Submodule.map_bot]
      exact bot_le
  have hint : DirectSum.IsInternal N := by
    by_cases hr : ∃ r, i + r = c * r
    · obtain ⟨r, hr⟩ := hr
      have hr₀ : 0 < c * r := by lia
      let f : {x : L // A.codim x = c * r} → σ.Flats (Ioi 0) := fun x =>
        ⟨x.1, show 0 < A.codim x.1 from x.2.symm ▸ hr₀⟩
      refine isInternal_of_eq_bot (f := f) (fun x hx => hN₂ x ?_) ?_
      · rintro ⟨s, hs, hs'⟩
        refine hx ⟨⟨x.point, hs.trans ?_⟩, rfl⟩
        obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hc
        have : (1 + c) * s = (1 + c) * r := by
          zify at hr hs' ⊢
          linarith
        rw [Nat.eq_of_mul_eq_mul_left (by lia) this]
      · have h₁ : (fun x => N (f x)) = fun x : {x : L // A.codim x = c * r} =>
            summand R A i x.1 := funext fun x => hN₁ (f x) ⟨r, x.2, hr⟩
        rw [h₁]
        exact h.isInternal_cohomology R htop hc hr
    · have h₁ := h.subsingleton_cohomology R htop (by lia) (q := i) fun x r _ h' => hr ⟨r, h'⟩
      rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
      have h₂ : ∀ x, N x = ⊥ := fun x => Subsingleton.elim _ _
      exact ⟨fun x => by rw [h₂ x]; exact disjoint_bot_left, Subsingleton.elim _ _⟩
  exact exists_sum_ind_equiv_of_isInternal hint hperm
    (fun x => characterTwist (σ.normalSign x)
      (σ.intervalRep R x (A.codim x.point - i - 2 : ℤ))) E hE

/-- **The action in degree zero is trivial**, for `c ≥ 2`. -/
theorem cohomologyRep_zero (h : A.IsCArrangement c) (htop : A.space ⊤ = ⊤) (hc : 2 ≤ c) (g : G)
    (z : CohomologyGroup R (TopCat.of (A.upperOpen ⊥)) 0) : σ.cohomologyRep R 0 g z = z := by
  classical
  let F : Submodule R (CohomologyGroup R (TopCat.of (A.upperOpen ⊥)) 0) :=
    LinearMap.eqLocus (σ.cohomologyRep R 0 g) LinearMap.id
  have hF : ⊤ ≤ F := by
    have h₁ := (h.isInternal_cohomology R htop hc (q := 0) (r := 0) (by simp)).submodule_iSup_eq_top
    refine h₁.symm.le.trans (iSup_le fun x => ?_)
    obtain ⟨x, hx⟩ := x
    obtain rfl : x = ⊤ := by
      by_contra hx'
      have := codim_pos (A := A) (lt_top_iff_ne_top.2 hx')
      rw [hx] at this
      simp at this
    rintro _ ⟨w, rfl⟩
    have h₂ := A.contractibleSpace_upperOpen_top
    refine (A.pullLinear_restrictCohomology R (σ.mem_iff g⁻¹) 0 (σ.order g⁻¹).map_bot
      (σ.order g⁻¹).map_top bot_le bot_le w).trans (congrArg _ ?_)
    exact (LinearMap.congr_fun (degPull_homotopic R (Nerve.homotopic_of_contractibleSpace _
      (ContinuousMap.id _)) 0) w).trans (degPull_id R 0 w)
  exact hF (Submodule.mem_top (x := z))

end FlatSystem.Symmetry

end TopComb
