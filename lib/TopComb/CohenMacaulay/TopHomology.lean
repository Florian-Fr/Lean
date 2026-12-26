module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector
public import TopComb.CohenMacaulay.Purity
public import TopComb.CohenMacaulay.Shellable
public import TopComb.Examples.MatroidComplex

/-!
# The homology in the top degree

* `TopComb.finrank_redHom_of_isAcyclicBelow`: let `K` be a finite complex of dimension at most `d`
  whose reduced homology over a field vanishes below the degree `d`. The dimension of the reduced
  homology in degree `d` is `(-1) ^ d` times the reduced Euler characteristic of `K`.
* `TopComb.IsCohenMacaulay.finrank_redHom`: **the homology of a finite Cohen–Macaulay complex in the
  top degree.**
* `TopComb.nonempty_homotopyEquiv_sphereBouquet_of_isShellable`: a shellable complex of dimension
  `d` is homotopy equivalent to a wedge of `|χ̃(K)|` spheres of dimension `d`.
* `TopComb.finrank_reducedSingularHomology_of_isShellable`: the dimensions of the reduced singular
  homology of a shellable complex.

## References

* A. Björner, *Topological methods*, in: Handbook of Combinatorics, 1995, Section 11.
* M. L. Wachs, *Poset topology: tools and applications*, arXiv:math/0602226.
-/

@[expose] public section

open Finset TauCeti TauCeti.PreAbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb

open SetChain

/-! ### Dimensions of the cycles -/

section Chains

variable {ι : Type*} [LinearOrder ι] {k : Type*} [Field k] {S : Set (Finset ι)}

variable (k S) in
/-- The cycles on the faces of `S` with `j` vertices. -/
noncomputable def cyclesOfCard (j : ℕ) : Submodule k (Finset ι →₀ k) :=
  Finsupp.supported k k (faces S j) ⊓ LinearMap.ker (bd k)

omit [LinearOrder ι] in
theorem finrank_supported (T : Set (Finset ι)) :
    Module.finrank k (Finsupp.supported k k T) = T.ncard :=
  (Module.finrank_eq_nat_card_basis ⟨Finsupp.supportedEquivFinsupp T⟩).trans (Nat.card_coe_set_eq T)

/-- The theorem on rank and nullity for the restriction of a linear map to a subspace. -/
theorem finrank_map_add_finrank_inf_ker {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (U : Submodule k V) [Module.Finite k U] (f : V →ₗ[k] W) :
    Module.finrank k (U.map f) + Module.finrank k (U ⊓ LinearMap.ker f : Submodule k V) =
      Module.finrank k U := by
  have h := (f.domRestrict U).finrank_range_add_finrank_ker
  rwa [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h

/-- The faces with `j + 1` vertices are counted by the cycles in this degree and the cycles in the
degree below, if the homology vanishes there. -/
theorem finrank_cyclesOfCard_succ (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) {j : ℕ}
    (hfin : (faces S (j + 1)).Finite) (hj : Acyc k S j) :
    Module.finrank k (cyclesOfCard k S (j + 1)) + Module.finrank k (cyclesOfCard k S j) =
      (faces S (j + 1)).ncard := by
  have := hfin.to_subtype
  have : Module.Finite k (Finsupp.supported k k (faces S (j + 1))) :=
    Module.Finite.equiv (Finsupp.supportedEquivFinsupp _).symm
  have h₁ : (Finsupp.supported k k (faces S (j + 1))).map (bd k) = cyclesOfCard k S j := by
    ext z
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨supp_bd k hS hc, bd_bd k c⟩
    · rintro ⟨hz, hbz⟩
      exact hj z hz hbz
  rw [← h₁, ← finrank_supported (k := k), add_comm]
  exact finrank_map_add_finrank_inf_ker _ _

/-- If the homology vanishes below, the dimension of the space of cycles is an alternating sum of
numbers of faces. -/
theorem finrank_cyclesOfCard (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (hfin : S.Finite) {n : ℕ}
    (hn : ∀ j < n, Acyc k S j) : (-1 : ℤ) ^ n * Module.finrank k (cyclesOfCard k S n) =
      ∑ i ∈ range (n + 1), (-1 : ℤ) ^ i * (faces S i).ncard := by
  induction n with
  | zero =>
    have : cyclesOfCard k S 0 = Finsupp.supported k k (faces S 0) := by
      refine inf_eq_left.2 fun c hc => ?_
      have hc' : ∀ t, c t ≠ 0 → t = ∅ := fun t ht =>
        card_eq_zero.1 ((supp_iff k).1 hc t ht).2
      have he : c = Finsupp.single ∅ (c ∅) := by
        ext t
        by_cases ht : t = ∅
        · subst ht
          simp
        · rw [Finsupp.single_eq_of_ne ht]
          by_contra h
          exact ht (hc' t h)
      rw [LinearMap.mem_ker, he, bd_single]
      simp [bdFace]
    rw [this, finrank_supported]
    simp
  | succ n ih =>
    have h := finrank_cyclesOfCard_succ (k := k) hS (j := n) (hfin.subset fun s hs => hs.1)
      (hn n n.lt_succ_self)
    rw [sum_range_succ, ← ih fun j hj => hn j (hj.trans n.lt_succ_self), ← h, pow_succ]
    push_cast
    ring

/-- If `S` has no faces with `d + 2` vertices, the homology in degree `d` is the space of the
cycles. -/
theorem finrank_redHom_eq_finrank_cyclesOfCard {d : ℕ} (hd : faces S (d + 2) = ∅) :
    Module.finrank k (RedHom k S d) = Module.finrank k (cyclesOfCard k S (d + 1)) := by
  refine (LinearEquiv.ofBijective (homClass k S d) ⟨?_, homClass_surjective d⟩).finrank_eq.symm
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨c, hc, hcz⟩ := homClass_eq_zero_iff.1 hz
  have hc0 : c = 0 := by
    have : c ∈ Finsupp.supported k k (faces S (d + 2)) := hc
    rwa [hd, Finsupp.supported_empty, Submodule.mem_bot] at this
  refine Subtype.ext ?_
  rw [← hcz, hc0, map_zero]
  rfl

end Chains

/-! ### Cohen–Macaulay complexes -/

section TopDegree

variable {ι : Type*} [LinearOrder ι] {k : Type*} [Field k] {K : PreAbstractSimplicialComplex ι}
  {d : ℕ}

omit [LinearOrder ι] in
/-- The reduced Euler characteristic is an alternating sum over all faces with the empty face. -/
theorem neg_reducedEulerChar_eq_sum_ncard (hK : K.faces.Finite) (hd : ∀ τ ∈ K, τ.card ≤ d + 1) :
    -K.reducedEulerChar =
      ∑ i ∈ range (d + 2), (-1 : ℤ) ^ i * (faces (augFaces K) i).ncard := by
  classical
  have hsucc : ∀ i, faces (augFaces K) (i + 1) = ↑(hK.toFinset.filter fun σ => σ.card = i + 1) := by
    intro i
    ext σ
    simp only [SetChain.faces, augFaces, Set.mem_ofPred_eq, coe_filter, Set.Finite.mem_toFinset]
    refine and_congr_left fun h => or_iff_right ?_
    rintro rfl
    simp at h
  have hzero : faces (augFaces K) 0 = {∅} := by
    ext σ
    simp only [SetChain.faces, Set.mem_ofPred_eq, card_eq_zero, Set.mem_singleton_iff]
    refine and_iff_right_of_imp ?_
    rintro rfl
    exact empty_mem_augFaces
  rw [sum_range_succ', hzero, reducedEulerChar_def, eulerChar_eq_sum_toFinset hK,
    ← sum_fiberwise_of_maps_to (s := hK.toFinset) (t := range (d + 1)) (g := fun σ => σ.card - 1)
      fun σ hσ => mem_range.2 (by have := hd σ (hK.mem_toFinset.1 hσ); omega)]
  rw [neg_sub, sub_eq_add_neg, add_comm, ← sum_neg_distrib]
  simp only [pow_zero, Set.ncard_singleton, Nat.cast_one, mul_one]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [hsucc, Set.ncard_coe_finset]
  have hf : (hK.toFinset.filter fun σ => σ.card - 1 = i) =
      hK.toFinset.filter fun σ => σ.card = i + 1 := by
    refine filter_congr fun σ hσ => ?_
    have := card_pos.2 (K.isRelLowerSet_faces (hK.mem_toFinset.1 hσ)).1
    omega
  rw [hf, sum_congr rfl fun σ hσ => by rw [(mem_filter.1 hσ).2], sum_const, nsmul_eq_mul]
  ring

/-- **The homology in the top degree.** Let `K` be a finite complex of dimension at most `d` whose
reduced homology over the field `k` vanishes below the degree `d`. Then
`dim H̃_d(K; k) = (-1) ^ d χ̃(K)`. -/
theorem finrank_redHom_of_isAcyclicBelow (hK : K.faces.Finite) (hd : ∀ τ ∈ K, τ.card ≤ d + 1)
    (h : IsAcyclicBelow k K (d + 1)) :
    (Module.finrank k (RedHom k (augFaces K) d) : ℤ) = (-1) ^ d * K.reducedEulerChar := by
  have hempty : faces (augFaces K) (d + 2) = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro σ ⟨rfl | hσ, hc⟩
    · simp at hc
    · have := hd σ hσ
      omega
  have hfin : (augFaces K).Finite := ((Set.finite_singleton ∅).union hK).subset fun _ h => h
  have h₁ := finrank_cyclesOfCard (k := k) augFaces_down hfin (h inferInstance)
  rw [← neg_reducedEulerChar_eq_sum_ncard hK hd, pow_succ] at h₁
  rw [finrank_redHom_eq_finrank_cyclesOfCard hempty]
  have : ((-1 : ℤ) ^ d) * (-1) ^ d = 1 := by rw [← mul_pow]; simp
  linear_combination (-(-1) ^ d) * h₁ + (-(Module.finrank k (cyclesOfCard k (augFaces K) (d + 1)) : ℤ)) * this

/-- **The homology of a Cohen–Macaulay complex in the top degree.** For a finite Cohen–Macaulay
complex `K ≠ ⊥` of dimension `d` over a field `k`, the reduced homology vanishes below the degree
`d`, and `dim H̃_d(K; k) = (-1) ^ d χ̃(K)`. -/
theorem IsCohenMacaulay.finrank_redHom (h : IsCohenMacaulay k K) (hK : K.faces.Finite)
    (hne : K ≠ ⊥) (hd : IsPure K d) :
    (Module.finrank k (RedHom k (augFaces K) d) : ℤ) = (-1) ^ d * K.reducedEulerChar := by
  obtain ⟨σ, hσ⟩ := exists_mem_of_ne_bot hne
  obtain ⟨τ, hτ, -, hc⟩ := hd.exists_coface hσ
  exact finrank_redHom_of_isAcyclicBelow hK (fun τ hτ => hd.card_le hτ) (hc ▸ h.isAcyclicBelow hτ)

end TopDegree

/-! ### Shellable complexes -/

section Shellable

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- The reduced Euler characteristic does not change under injective maps of the vertices. -/
theorem reducedEulerChar_map_of_injective {κ : Type*} [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) : (K.map f).reducedEulerChar = K.reducedEulerChar := by
  let e : TauCeti.SetLike.Face K ≃ TauCeti.SetLike.Face (K.map f) :=
    Equiv.ofBijective (fun σ => ⟨σ.1.image f, mem_map_iff.2 ⟨σ.1, σ.2, rfl⟩⟩)
      ⟨fun _ _ h => Subtype.ext (image_injective hf (congrArg Subtype.val h)), fun τ =>
        have ⟨σ, hσ, h⟩ := mem_map_iff.1 τ.2
        ⟨⟨σ, hσ⟩, Subtype.ext h⟩⟩
  rw [reducedEulerChar_def, reducedEulerChar_def, eulerChar_def, eulerChar_def,
    ← finsum_comp_equiv e]
  refine congrArg (· - 1) (finsum_congr fun σ => ?_)
  exact congrArg (fun n : ℕ => (-1 : ℤ) ^ (n + 1)) (card_image_of_injective σ.1 hf)

/-- **Shellable complexes and their Euler characteristic.** A shellable complex `K ≠ ⊥` of dimension
`d` is homotopy equivalent to a wedge of `|χ̃(K)|` spheres of dimension `d`. The sign of `χ̃(K)` is
`(-1) ^ d`, see `TopComb.natAbs_reducedEulerChar_of_isShellable`. -/
theorem nonempty_homotopyEquiv_sphereBouquet_of_isShellable (hK : K.IsShellable d) (hne : K ≠ ⊥) :
    (K.reducedEulerChar.natAbs : ℤ) = (-1) ^ d * K.reducedEulerChar ∧
      Nonempty (Nerve.Poly K ≃ₕ TopCat.sphereBouquet K.reducedEulerChar.natAbs d) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_mem_of_ne_bot hne
  obtain ⟨a, ha⟩ := (K.isRelLowerSet_faces hσ).1
  have hv : Nonempty {a : ι // ({a} : Finset ι) ∈ K} := ⟨⟨a, singleton_mem_of_mem hσ ha⟩⟩
  have hinj := (Function.Embedding.subtype fun a : ι => ({a} : Finset ι) ∈ K).injective
  have hK' : (PreCx.toCx K).IsShellable d := by
    rw [AbstractSimplicialComplex.isShellable_def]
    refine (isShellable_map_iff hinj).1 ?_
    rwa [PreCx.toCx_map]
  obtain ⟨n, hn, ⟨e⟩⟩ :=
    PaperLib.AbstractSimplicialComplex.IsShellable.exists_realizationHomotopyEquivSphereBouquet hK'
  have hχ : (n : ℤ) = (-1) ^ d * K.reducedEulerChar := by
    rw [AbstractSimplicialComplex.isShellable_def] at hK'
    rw [← hn, hNumber_self hK'.finite_faces fun _ hσ => hK'.isPure.card_le hσ,
      ← reducedEulerChar_map_of_injective (K := (PreCx.toCx K).toPreAbstractSimplicialComplex) hinj,
      PreCx.toCx_map]
    ring
  have habs : K.reducedEulerChar.natAbs = n := by
    have := congrArg Int.natAbs hχ
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this.symm
  rw [habs]
  exact ⟨hχ, ⟨(PreCx.polyHomeomorph (⊤ : AbstractSimplicialComplex ι)
    (PreAbstractSimplicialComplex.le_top K)).symm.toHomotopyEquiv.trans e⟩⟩

theorem natAbs_reducedEulerChar_of_isShellable (hK : K.IsShellable d) (hne : K ≠ ⊥) :
    (K.reducedEulerChar.natAbs : ℤ) = (-1) ^ d * K.reducedEulerChar :=
  (nonempty_homotopyEquiv_sphereBouquet_of_isShellable hK hne).1

/-- **The reduced singular homology of a shellable complex** `K ≠ ⊥` of dimension `d` over a field:
it has dimension `|χ̃(K)|` in degree `d` and vanishes in all other degrees. -/
theorem finrank_reducedSingularHomology_of_isShellable (k : Type) [Field k] {ι : Type}
    {K : PreAbstractSimplicialComplex ι} (hK : K.IsShellable d) (hne : K ≠ ⊥) (q : ℕ) :
    Module.finrank k ((reducedSingularHomologyFunctor (ModuleCat.of k k) q).obj
      (TopCat.of (Nerve.Poly K))) = if q = d then K.reducedEulerChar.natAbs else 0 := by
  obtain ⟨-, ⟨e⟩⟩ := nonempty_homotopyEquiv_sphereBouquet_of_isShellable hK hne
  exact (e.reducedSingularHomologyIso (ModuleCat.of k k) q).toLinearEquiv.finrank_eq.trans
    (TopCat.finrank_reducedSingularHomology_sphereBouquet k _ d q)

end Shellable

end TopComb
