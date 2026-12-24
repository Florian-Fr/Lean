module

public import TopComb.EquivariantHomotopy.TorusRep.LinearGenerators

/-!
# The unit sphere of a representation of a torus

The dimension function of a real representation of a torus is `n + 2 ∑ᵢ [L ≤ ker χᵢ]` for finitely
many nontrivial characters `χᵢ`. The representation is therefore the sum of a trivial representation
and of the complex lines of these characters, and its unit sphere is the join of a sphere with
trivial action and of finitely many circles (T. tom Dieck, *Transformation Groups*, II (10.2)).

* `TopComb.TorusRep.even_card_kernels`: nontrivial weights occur in pairs;
* `TopComb.TorusRep.exists_splitting`: the dimension function of a representation.
-/

@[expose] public section

noncomputable section

open Set MulAction Module

namespace TopComb.TorusRep

universe u

open HomotopyRep

open scoped Classical in
/-- Let the numbers `#{i | L ≤ F i}`, for closed `L`, be `n + 2 (c - c')` for the counting functions
`c`, `c'` of two families of characters. Then every proper subgroup occurs an even number of times
in the family `F` of closed subgroups. -/
theorem even_card_kernels {T : Type u} [CommGroup T] [TopologicalSpace T] {N n m m' : ℕ}
    (F : Fin N → Subgroup T) (hF : ∀ i, IsClosed (F i : Set T)) (χ : Fin m → T →ₜ* Circle)
    (χ' : Fin m' → T →ₜ* Circle)
    (h : ∀ L : Subgroup T, IsClosed (L : Set T) →
      (Finset.univ.filter fun i => L ≤ F i).card + 2 * count χ' L = n + 2 * count χ L)
    {S : Subgroup T} (hS : S ≠ ⊤) : Even (Finset.univ.filter fun i => F i = S).card := by
  have hcl (c : T →ₜ* Circle) : IsClosed (c.toMonoidHom.ker : Set T) :=
    isClosed_singleton.preimage c.continuous
  let f : Fin N ⊕ Fin m' ⊕ Fin m' → Subgroup T := Sum.elim F
    (Sum.elim (fun i => (χ' i).toMonoidHom.ker) fun i => (χ' i).toMonoidHom.ker)
  let g : Fin n ⊕ Fin m ⊕ Fin m → Subgroup T := Sum.elim (fun _ => ⊤)
    (Sum.elim (fun i => (χ i).toMonoidHom.ker) fun i => (χ i).toMonoidHom.ker)
  have h1 := card_fiber_eq_of_card_above_eq f g (fun a ha => by
    have hc : IsClosed (a : Set T) := by
      rcases ha with ⟨i | i | i, rfl⟩ | ⟨i | i | i, rfl⟩
      exacts [hF i, hcl _, hcl _, isClosed_univ, hcl _, hcl _]
    have h2 := h a hc
    rw [Finset.card_filter] at h2
    rw [Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h3 : ∑ i : Fin n, (if a ≤ g (.inl i) then 1 else 0) = n := by
      simp [g]
    rw [h3]
    change _ + (count χ' a + count χ' a) = n + (count χ a + count χ a)
    change (∑ i, if a ≤ F i then 1 else 0) + _ = _
    omega) S
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type] at h1
  have h3 : ∑ i : Fin n, (if g (.inl i) = S then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hS h.symm
  rw [h3] at h1
  change (∑ i, if F i = S then 1 else 0) + ((∑ i : Fin m', if f (.inr (.inl i)) = S then 1 else 0) +
    ∑ i : Fin m', if f (.inr (.inl i)) = S then 1 else 0) = 0 +
    ((∑ i : Fin m, if g (.inr (.inl i)) = S then 1 else 0) +
      ∑ i : Fin m, if g (.inr (.inl i)) = S then 1 else 0) at h1
  rw [Finset.card_filter, Nat.even_iff]
  omega

variable {T V : Type u} [CommGroup T] [TopologicalSpace T] [CompactSpace T] [ConnectedSpace T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (ρ : T →* (V ≃ₗᵢ[ℝ] V)) [hρ : Fact (Continuous fun p : T × V => ρ p.1 p.2)]

/-- **The dimension function of a representation of a torus** is the one of the sum of a trivial
representation and of the complex lines of finitely many nontrivial characters. -/
theorem exists_splitting (hT : TopologicalGroup.IsFiniteDimRealLieGroup T) :
    ∃ (m : ℕ) (ψ : Fin m → T →ₜ* Circle), (∀ i, Function.Surjective (ψ i)) ∧
      ∀ L : Subgroup T, IsClosed (L : Set T) →
        RepSphere.dim ρ L = RepSphere.dim ρ ⊤ + 2 * count ψ L := by
  classical
  have := hT.isTopologicalGroup
  let _ := vecAction ρ
  have hl := vecAction_isometric ρ
  have ha := vecAction_add ρ
  have : ContinuousSMul T V := ⟨hρ.out⟩
  obtain ⟨φ, hφ⟩ := TorusWeights.exists_weights (LinearSphere.operators hl ha)
    (LinearSphere.continuous_operators hl ha)
  have hdim (L : Subgroup T) (hL : IsClosed (L : Set T)) : RepSphere.dim ρ L =
      (Finset.univ.filter fun i => L ≤ (φ i).toMonoidHom.ker).card :=
    (LinearSphere.operators_fixed hl ha L).symm.trans
      (TorusWeights.fixedDim_eq_card _ (LinearSphere.continuous_operators hl ha) φ hφ L hL)
  have hfin : (range fun x : RepSphere ρ => stabilizer T x).Finite :=
    finite_stabilizers (finite_range_orbitTypeOf_sphere hT hl ha)
  obtain ⟨m, m', χ, χ', -, -, h⟩ := exists_characters hT hfin (hasDimensions_dim ρ)
  let F := fun i => (φ i).toMonoidHom.ker
  let N (S : Subgroup T) : ℕ := (Finset.univ.filter fun i => F i = S).card
  have hN {S : Subgroup T} (hS : S ≠ ⊤) : 2 * (N S / 2) = N S :=
    Nat.two_mul_div_two_of_even (even_card_kernels F
      (fun i => isClosed_singleton.preimage (φ i).continuous) χ χ'
      (fun L hL => by rw [← h L hL, hdim L hL]) hS)
  let D := (Finset.univ.image F).erase ⊤
  have hD : ∀ S ∈ D, ∃ c : T →ₜ* Circle, Function.Surjective c ∧ S = c.toMonoidHom.ker := by
    intro S hS
    obtain ⟨hne, hS⟩ := Finset.mem_erase.mp hS
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hS
    refine ⟨φ i, TorusWeights.surjective_of_ne_one fun h1 => hne ?_, rfl⟩
    exact (Subgroup.eq_top_iff' _).mpr fun g => DFunLike.congr_fun h1 g
  choose! ψ hψ using hD
  obtain ⟨p, c, hc, hcount⟩ := exists_family D ψ hψ fun S => N S / 2
  refine ⟨p, c, hc, fun L hL => ?_⟩
  have h1 : (Finset.univ.filter fun i => L ≤ F i).card = N ⊤ + ∑ S ∈ D with L ≤ S, N S := by
    have h2 : (Finset.univ.filter fun i => L ≤ F i).card =
        ∑ S ∈ insert ⊤ (D.filter (L ≤ ·)), N S := by
      rw [Finset.card_eq_sum_card_fiberwise (f := F) (t := insert ⊤ (D.filter (L ≤ ·)))]
      · refine Finset.sum_congr rfl fun S hS => congrArg Finset.card ?_
        rw [Finset.filter_filter]
        refine Finset.filter_congr fun i _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
        rw [h]
        rcases Finset.mem_insert.mp hS with rfl | hS
        · exact le_top
        · exact (Finset.mem_filter.mp hS).2
      · intro i hi
        by_cases hi' : F i = ⊤
        · exact Finset.mem_insert.mpr (.inl hi')
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hi', Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩,
              (Finset.mem_filter.mp hi).2⟩)
    rw [h2, Finset.sum_insert fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl]
  have h2 : RepSphere.dim ρ ⊤ = N ⊤ := (hdim ⊤ isClosed_univ).trans (congrArg Finset.card
    (Finset.filter_congr fun i _ => top_le_iff))
  rw [hdim L hL, h2, hcount, Finset.mul_sum]
  refine h1.trans (congrArg _ (Finset.sum_congr rfl fun S hS => ?_))
  exact (hN (Finset.mem_erase.mp (Finset.mem_filter.mp hS).1).1).symm

end TopComb.TorusRep
