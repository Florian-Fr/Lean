module

public import TopComb.EquivariantRetracts.StrataExtension.Extension
public import TopComb.TransformationGroups.HomotopyDimension
public import TopComb.EquivariantRetracts.Products

/-!
# Equivariant homotopies controlled by the dimension of the orbit spaces of the strata

Let `G` be a compact Lie group, `(M, A)` a pair of compact `G`-ENRs and `Y` a `G`-space.

* `TopComb.IsGENR.homotopyDomain`: `A × [0,1] ∪ M × {0,1}` is a `G`-ENR.
* `TopComb.IsGENR.exists_homotopy_extension_of_isConnBelow`: two equivariant maps `M → Y` and an
  equivariant homotopy between their restrictions to `A` are given. If for each isotropy group `K`
  of a point of `M ∖ A` there is `n` with `dim (M_(K) ∖ A)/G ≤ n` such that `Y^K` is nonempty and
  `πᵢ(Y^K) = 0` for `i < n + 1`, then the homotopy extends to an equivariant homotopy between the
  maps.
* `TopComb.IsGENR.exists_homotopy_of_isConnBelow`: the case without a subspace.

This is `TopComb.IsGENR.exists_extension_of_isConnBelow` for the pair
`(M × [0,1], A × [0,1] ∪ M × {0,1})`.
-/

@[expose] public section

open Set Topology MulAction TopologicalSpace

namespace TopComb

attribute [local instance] homotopyAction

local notation "I" => unitInterval

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G] {M : Type v}
  [TopologicalSpace M] [MulAction G M]

/-- The product `A × S` of an invariant subspace of `M` and a set of times, as an invariant
subspace of the cylinder. -/
def timeSlab (A : SubMulAction G M) (S : Set I) : SubMulAction G (M × I) where
  carrier := (A : Set M) ×ˢ S
  smul_mem' g _ hp := ⟨A.smul_mem g hp.1, hp.2⟩

/-- `A × S` is a `G`-ENR if `A` is a `G`-ENR and `S` is a Euclidean neighbourhood retract. -/
theorem IsGENR.timeSlab (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {A : SubMulAction G M}
    (hA : IsGENR G A) {S : Set I} (hS : IsENR S) : IsGENR G (TopComb.timeSlab A S) := by
  let _ : MulAction G S :=
    { smul := fun _ t ↦ t
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  exact (hA.prod hG (isGENR_of_trivial hG hS fun _ _ ↦ rfl)).of_homeomorph
    { toFun := fun p ↦ ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
      invFun := fun p ↦ (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop } fun _ _ ↦ rfl

/-- The unit interval is a Euclidean neighbourhood retract. -/
theorem isENR_unitInterval : IsENR I :=
  isENR_of_retraction (F := ℝ) (g := Subtype.val) (U := univ) (r := projIcc 0 1 zero_le_one)
    continuous_subtype_val isOpen_univ (fun _ ↦ mem_univ _) continuous_projIcc.continuousOn
    fun x ↦ projIcc_val _ x

/-- The end points of the unit interval form a Euclidean neighbourhood retract. -/
theorem isENR_zero_one : IsENR ({0, 1} : Set I) := by
  classical
  refine isENR_of_retraction (F := ℝ) (g := fun t ↦ ((t : I) : ℝ)) (U := {1 / 2}ᶜ)
    (r := fun x ↦ if x < 1 / 2 then ⟨0, Or.inl rfl⟩ else ⟨1, Or.inr rfl⟩) (by fun_prop)
    isOpen_compl_singleton ?_ ?_ ?_
  · rintro ⟨_, rfl | rfl⟩ <;> norm_num
  · intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    rcases lt_or_gt_of_ne (show x ≠ 1 / 2 from hx) with h | h
    · refine (continuousAt_const (y := (⟨0, Or.inl rfl⟩ : ({0, 1} : Set I)))).congr ?_
      filter_upwards [Iio_mem_nhds h] with y hy
      exact (ite_eq_left hy).symm
    · refine (continuousAt_const (y := (⟨1, Or.inr rfl⟩ : ({0, 1} : Set I)))).congr ?_
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact (ite_eq_right (not_lt.2 (le_of_lt hy))).symm
  · rintro ⟨_, rfl | rfl⟩
    · exact ite_eq_left (by norm_num)
    · exact ite_eq_right (by norm_num)

/-- The cylinder over a `G`-ENR is a `G`-ENR. -/
theorem IsGENR.cylinder (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsGENR G M) :
    IsGENR G (M × I) := by
  let _ : MulAction G I :=
    { smul := fun _ t ↦ t
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  exact (hM.prod hG (isGENR_of_trivial hG isENR_unitInterval fun _ _ ↦ rfl)).of_homeomorph
    (Homeomorph.refl _) fun _ _ ↦ rfl

/-- The invariant subspace `A × [0,1] ∪ M × {0,1}` of the cylinder over `M`. -/
def cylinderBoundary (A : SubMulAction G M) : SubMulAction G (M × I) where
  carrier := homotopyDomain (A : Set M) {0, 1}
  smul_mem' g p hp := smul_mem_homotopyDomain (fun g _ hx ↦ A.smul_mem g hx) _ g p hp

/-- For a pair `(M, A)` of `G`-ENRs the subspace `A × [0,1] ∪ M × {0,1}` of `M × [0,1]` is a
`G`-ENR. -/
theorem IsGENR.cylinderBoundary (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsGENR G M) {A : SubMulAction G M} (hA : IsClosed (A : Set M)) (hAG : IsGENR G A) :
    IsGENR G (TopComb.cylinderBoundary A) := by
  have htop : IsGENR G (⊤ : SubMulAction G M) := hM.of_isOpen hG ⊤ isOpen_univ
  have hc : IsClosed ({0, 1} : Set I) := (toFinite _).isClosed
  have hI : IsENR (univ : Set I) := isENR_unitInterval.of_homeomorph (Homeomorph.Set.univ I).symm
  refine (hM.cylinder hG).union hG (A := TopComb.timeSlab A univ)
    (B := TopComb.timeSlab ⊤ {0, 1}) (C := TopComb.timeSlab A {0, 1})
    (hA.prod isClosed_univ) (isClosed_univ.prod hc) ?_ rfl (hAG.timeSlab hG hI)
    (htop.timeSlab hG isENR_zero_one) (hAG.timeSlab hG isENR_zero_one)
  ext p
  exact ⟨fun h ↦ ⟨⟨h.1, trivial⟩, trivial, h.2⟩, fun h ↦ ⟨h.1.1, h.2.2⟩⟩

variable [CompactSpace M] {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- **Extension of equivariant homotopies controlled by the dimension of orbit spaces.** Let `G`
be a compact Lie group, `M` a compact `G`-ENR, `A` a closed invariant subspace which is a `G`-ENR,
and `Y` a `G`-space. For each isotropy group `K` of a point of `M ∖ A` let there be `n` with
`dim (M_(K) ∖ A)/G ≤ n` such that `Y^K` is nonempty and `πᵢ(Y^K) = 0` for `i < n + 1`. If `f₀` and
`f₁` are equivariant maps `M → Y` and `h` is an equivariant homotopy from `f₀|A` to `f₁|A`, then
`h` extends to an equivariant homotopy from `f₀` to `f₁`. -/
theorem IsGENR.exists_homotopy_extension_of_isConnBelow
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsGENR G M) (A : SubMulAction G M)
    (hA : IsClosed (A : Set M)) (hAG : IsGENR G A)
    (hY : ∀ x ∉ A, ∃ n : ℕ, HasCoveringDimLE (Quotient.mk (orbitRel G M) ''
      (TopComb.pointsOfType G (stabilizer G x) \ A) : Set (orbitRel.Quotient G M)) n ∧
      IsConnBelow (n + 1) (MulAction.fixedPoints (stabilizer G x) Y)) (f₀ f₁ : C(M, Y))
    (hf₀ : ∀ (g : G) x, f₀ (g • x) = g • f₀ x) (hf₁ : ∀ (g : G) x, f₁ (g • x) = g • f₁ x)
    (h : C(A × I, Y)) (hh : ∀ (g : G) (a : A) t, h (g • a, t) = g • h (a, t))
    (h0 : ∀ a, h (a, 0) = f₀ a) (h1 : ∀ a, h (a, 1) = f₁ a) :
    ∃ H : C(M × I, Y), (∀ (g : G) x t, H (g • x, t) = g • H (x, t)) ∧ (∀ x, H (x, 0) = f₀ x) ∧
      (∀ x, H (x, 1) = f₁ x) ∧ ∀ (a : A) t, H (a, t) = h (a, t) := by
  classical
  have := hG.isTopologicalGroup
  have := hM.continuousSMul
  have := hM.isENR.metrizableSpace
  have hc : IsClosed ({0, 1} : Set I) := (toFinite _).isClosed
  let e : M × I → Y := fun p ↦ if p.2 = 0 then f₀ p.1 else f₁ p.1
  have he0 : ∀ x, e (x, 0) = f₀ x := fun x ↦ ite_eq_left rfl
  have he1 : ∀ x, e (x, 1) = f₁ x := fun x ↦ ite_eq_right one_ne_zero
  have hec : ContinuousOn e (univ ×ˢ ({0, 1} : Set I)) := by
    have k0 : ContinuousOn e (univ ×ˢ ({0} : Set I)) :=
      (f₀.continuous.comp continuous_fst).continuousOn.congr (by
        rintro ⟨x, t⟩ ⟨-, rfl⟩
        exact he0 x)
    have k1 : ContinuousOn e (univ ×ˢ ({1} : Set I)) :=
      (f₁.continuous.comp continuous_fst).continuousOn.congr (by
        rintro ⟨x, t⟩ ⟨-, rfl⟩
        exact he1 x)
    rw [insert_eq, prod_union]
    exact k0.union_of_isClosed k1 (isClosed_univ.prod isClosed_singleton)
      (isClosed_univ.prod isClosed_singleton)
  obtain ⟨F, hFG, hFh, hFe⟩ := exists_equivariant_homotopy_data (G := G) hA
    (fun g x hx ↦ A.smul_mem g hx) hc h (fun g a t ↦ hh g a t) e hec (by
      rintro g x t (rfl | rfl)
      · rw [he0, he0, hf₀]
      · rw [he1, he1, hf₁]) (by
      rintro a t (rfl | rfl)
      · rw [he0, h0]
      · rw [he1, h1])
  obtain ⟨H, hHG, hHF⟩ := (hM.cylinder hG).exists_extension_of_isConnBelow (Y := Y) hG
    (TopComb.cylinderBoundary A) (isClosed_homotopyDomain hA hc) (hM.cylinderBoundary hG hA hAG)
    (by
      intro p hp
      have hpA : p.1 ∉ A := fun h ↦ hp (Or.inl ⟨h, trivial⟩)
      obtain ⟨n, hn, hYn⟩ := hY p.1 hpA
      rw [stabilizer_homotopyAction]
      exact ⟨n + 1, hasCoveringDimLE_homotopyDomain _ hn, hYn⟩) F (fun g a ↦ hFG g a)
  refine ⟨H, fun g x t ↦ hHG g (x, t), fun x ↦ ?_, fun x ↦ ?_, fun a t ↦ ?_⟩
  · exact (hHF ⟨(x, 0), Or.inr ⟨trivial, Or.inl rfl⟩⟩).trans ((hFe x 0 (Or.inl rfl)).trans (he0 x))
  · exact (hHF ⟨(x, 1), Or.inr ⟨trivial, Or.inr rfl⟩⟩).trans ((hFe x 1 (Or.inr rfl)).trans (he1 x))
  · exact (hHF ⟨(a, t), Or.inl ⟨a.2, trivial⟩⟩).trans (hFh a t)

/-- **Uniqueness up to equivariant homotopy.** Let `M` be a compact `G`-ENR for a compact Lie
group `G`. If for each isotropy group `K` of a point of `M` there is `n` with `dim M_(K)/G ≤ n` such
that `Y^K` is nonempty and `πᵢ(Y^K) = 0` for `i < n + 1`, then any two equivariant maps `M → Y` are
equivariantly homotopic. -/
theorem IsGENR.exists_homotopy_of_isConnBelow
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsGENR G M)
    (hY : ∀ x : M, ∃ n : ℕ, HasCoveringDimLE (Quotient.mk (orbitRel G M) ''
      TopComb.pointsOfType G (stabilizer G x) : Set (orbitRel.Quotient G M)) n ∧
      IsConnBelow (n + 1) (MulAction.fixedPoints (stabilizer G x) Y)) (f₀ f₁ : C(M, Y))
    (hf₀ : ∀ (g : G) x, f₀ (g • x) = g • f₀ x) (hf₁ : ∀ (g : G) x, f₁ (g • x) = g • f₁ x) :
    ∃ H : C(M × I, Y), (∀ (g : G) x t, H (g • x, t) = g • H (x, t)) ∧ (∀ x, H (x, 0) = f₀ x) ∧
      ∀ x, H (x, 1) = f₁ x := by
  have hE : IsEmpty (⊥ : SubMulAction G M) := ⟨fun x ↦ x.2⟩
  obtain ⟨H, h1, h2, h3, -⟩ := hM.exists_homotopy_extension_of_isConnBelow hG ⊥ isClosed_empty
    (Or.inl hE) (fun x _ ↦ by
      obtain ⟨n, hn, hYn⟩ := hY x
      refine ⟨n, ?_, hYn⟩
      have : TopComb.pointsOfType G (stabilizer G x) \ ((⊥ : SubMulAction G M) : Set M) =
          TopComb.pointsOfType G (stabilizer G x) := sdiff_empty
      rwa [this]) f₀ f₁ hf₀ hf₁
    ⟨fun p ↦ hE.elim p.1, continuous_of_discreteTopology⟩ (fun _ a ↦ hE.elim a)
    (fun a ↦ hE.elim a) fun a ↦ hE.elim a
  exact ⟨H, h1, h2, h3⟩

end TopComb
