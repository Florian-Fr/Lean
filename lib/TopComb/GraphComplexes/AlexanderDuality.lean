module

public import TopComb.CohenMacaulay.Homology
public import TopComb.Simplicial.Homology.Join
public import PaperLib.Topology.ComplementPolyhedralProduct.AlexanderDual
public import TopComb.GraphComplexes.ChainCoefficients

/-!
# Combinatorial Alexander duality

Let `K` be a simplicial complex on a finite set of `n` vertices. The faces of the Alexander dual
`K*` (`PreAbstractSimplicialComplex.alexanderDual`) are the sets whose complement is not a face of
`K`. For every commutative ring `R` there are isomorphisms

  `H̃_i(K; R) ≅ H̃^{n - i - 3}(K*; R)`

between the reduced simplicial homology of `K` and the reduced simplicial cohomology of `K*`.

* `TopComb.SetChain.RedCohom R S d`: the reduced simplicial cohomology of a family of faces `S`, for
  the chains `TopComb.SetChain`.
* `TopComb.SetChain.redCohomDualEquiv`: over a field, the cohomology is the dual space of the
  homology.
* `TopComb.SetChain.alexanderDualityEquiv`: the duality isomorphism for a family of faces and the
  family `TopComb.SetChain.dualFaces` of the complements of the other sets.
* `TopComb.nonempty_alexanderDuality`: the duality for a complex and its Alexander dual.
* `TopComb.finrank_redHom_alexanderDual`: over a field, `H̃_i(K)` and `H̃_{n - i - 3}(K*)` have
  the same dimension.

The proof is the elementary one. The complement of sets, with a sign, exchanges the boundary and the
coboundary of the full simplex. A cocycle on `K*` corresponds to a chain of the full simplex modulo
the chains of `K` whose boundary is in `K`, and since the full simplex has no homology,
the boundary gives an isomorphism of the relative homology with the homology of `K`.

## References

* A. Björner, M. Tancer, *Combinatorial Alexander duality — a short and elementary proof*,
  Discrete Comput. Geom. 42 (2009), 586–593, arXiv:0710.1172.
-/

@[expose] public section

noncomputable section

open Finset Finsupp

namespace TopComb.SetChain

/-! ### Reduced simplicial cohomology -/

section Cohomology

variable {α : Type*} [LinearOrder α] (R : Type*) [CommRing R] (S : Set (Finset α))

/-- The reduced cocycles in degree `d`: the functions on faces with `d + 1` vertices whose sum with
signs over the boundary of each face with `d + 2` vertices is zero. -/
def cocycles (d : ℕ) : Submodule R (Finset α → R) where
  carrier := {φ | ∀ t ∈ faces S (d + 2), pair R φ (bdFace R t) = 0}
  add_mem' {φ ψ} hφ hψ t ht := by
    have h1 := hφ t ht
    have h2 := hψ t ht
    rw [pair_bdFace] at h1 h2 ⊢
    simp only [Pi.add_apply, mul_add, sum_add_distrib, h1, h2, add_zero]
  zero_mem' t _ := by rw [pair_bdFace]; simp
  smul_mem' r φ hφ t ht := by
    have h1 := hφ t ht
    rw [pair_bdFace] at h1 ⊢
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, ← Finset.mul_sum, h1, mul_zero]

/-- The reduced coboundaries in degree `d`. Functions that are zero on the faces of `S` with `d + 1`
vertices are included, because only the values on faces are relevant. -/
def coboundaries (d : ℕ) : Submodule R (Finset α → R) where
  carrier := {φ | ∃ ψ : Finset α → R, ∀ t ∈ faces S (d + 1), φ t = pair R ψ (bdFace R t)}
  add_mem' := by
    rintro φ φ' ⟨ψ, hψ⟩ ⟨ψ', hψ'⟩
    refine ⟨ψ + ψ', fun t ht => ?_⟩
    rw [Pi.add_apply, hψ t ht, hψ' t ht]
    simp only [pair_bdFace, Pi.add_apply, mul_add, sum_add_distrib]
  zero_mem' := ⟨0, fun t _ => by simp [pair_bdFace]⟩
  smul_mem' := by
    rintro r φ ⟨ψ, hψ⟩
    refine ⟨r • ψ, fun t ht => ?_⟩
    rw [Pi.smul_apply, hψ t ht]
    simp only [pair_bdFace, Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, ← Finset.mul_sum]

/-- The reduced simplicial cohomology `H̃^d(S; R)`: cocycles modulo coboundaries. -/
abbrev RedCohom (d : ℕ) : Type _ :=
  cocycles R S d ⧸ (coboundaries R S d).submoduleOf (cocycles R S d)

variable {R S}

omit [LinearOrder α] in
theorem pair_eq_of_forall (g : (Finset α →₀ R) →ₗ[R] R) :
    pair R (fun t => g (single t 1)) = g := by
  ext t
  simp [pair_single]

theorem isCocycle_of_mem {d : ℕ} {φ : Finset α → R} (h : φ ∈ cocycles R S d) :
    IsCocycle S φ d := isCocycle_of_forall φ d h

/-- **Universal coefficients over a field**: the reduced cohomology is the dual space of the reduced
homology, by the Kronecker pairing. -/
def redCohomDualEquiv {k : Type*} [Field k] (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (d : ℕ) :
    RedCohom k S d ≃ₗ[k] Module.Dual k (RedHom k S d) := by
  let Φ : cocycles k S d →ₗ[k] Module.Dual k (RedHom k S d) :=
    { toFun := fun φ => RedHom.pairing (isCocycle_of_mem φ.2)
      map_add' := fun φ ψ => by
        ext x
        obtain ⟨z, rfl⟩ := homClass_surjective d x
        rw [LinearMap.add_apply, RedHom.pairing_homClass, RedHom.pairing_homClass,
          RedHom.pairing_homClass, pair_apply, pair_apply, pair_apply, ← Finsupp.sum_add]
        exact Finsupp.sum_congr fun s _ => mul_add _ _ _
      map_smul' := fun r φ => by
        ext x
        obtain ⟨z, rfl⟩ := homClass_surjective d x
        rw [LinearMap.smul_apply, RedHom.pairing_homClass, RedHom.pairing_homClass, pair_apply,
          pair_apply, Finsupp.smul_sum]
        exact Finsupp.sum_congr fun s _ => mul_left_comm _ _ _ }
  have hΦ : Function.Surjective Φ := by
    intro l
    obtain ⟨g, hg⟩ := LinearMap.exists_extend (l ∘ₗ homClass k S d)
    have hg' : ∀ z (hz : z ∈ cycles k S d), g z = l (homClass k S d ⟨z, hz⟩) := fun z hz =>
      LinearMap.congr_fun hg ⟨z, hz⟩
    refine ⟨⟨fun t => g (single t 1), fun t ht => ?_⟩, ?_⟩
    · rw [pair_eq_of_forall, ← bd_single_one]
      have ht' : supp k S (d + 2) (single t 1) := single_mem_supported k _ ht
      rw [hg' _ (bd_mem_cycles hS ht'), homClass_bd hS ht', map_zero]
    · ext x
      obtain ⟨z, rfl⟩ := homClass_surjective d x
      change pair k (fun t => g (single t 1)) z = _
      rw [pair_eq_of_forall, hg' z z.2]
  have hker : (coboundaries k S d).submoduleOf (cocycles k S d) = LinearMap.ker Φ := by
    ext φ
    rw [Submodule.submoduleOf, Submodule.mem_comap, LinearMap.mem_ker]
    constructor
    · rintro ⟨ψ, hψ⟩
      ext x
      obtain ⟨z, rfl⟩ := homClass_surjective d x
      change pair k φ.1 z = 0
      have h : pair k φ.1 z = pair k ψ (bd k z) := by
        conv_lhs => rw [← Finsupp.sum_single (z : Finset α →₀ k)]
        conv_rhs => rw [← Finsupp.sum_single (z : Finset α →₀ k)]
        simp only [Finsupp.sum, map_sum]
        refine sum_congr rfl fun s hs => ?_
        rw [pair_single, bd_single, map_smul, smul_eq_mul, show φ.1 s = _ from hψ s (z.2.1 hs)]
      rw [h, z.2.2, map_zero]
    · intro h
      obtain ⟨g, hg⟩ := GraphComplexes.exists_factor (Finsupp.supported k k (faces S (d + 1)))
        (bd k) (pair k φ.1) fun z hz hbz => LinearMap.congr_fun h (homClass k S d ⟨z, hz, hbz⟩)
      refine ⟨fun t => g (single t 1), fun t ht => ?_⟩
      rw [pair_eq_of_forall, ← bd_single_one, hg _ (single_mem_supported k _ ht), pair_single,
        one_mul]
      rfl
  exact (Submodule.quotEquivOfEq _ _ hker).trans (Φ.quotKerEquivOfSurjective hΦ)

end Cohomology

/-! ### The duality -/

section Duality

variable {α : Type*} [LinearOrder α] [Fintype α] (R : Type*) [CommRing R]

/-- The sets whose complement is not in `S`. This is `TopComb.Leray.dualOn` for the ground set
`Finset.univ`. -/
def dualFaces (S : Set (Finset α)) : Set (Finset α) := {t | tᶜ ∉ S}

/-- The sign `∏_{v ∈ t} (-1)^{#{w | w < v}}` of a set of vertices. -/
def dualSign (t : Finset α) : R := ∏ v ∈ t, (-1) ^ #{w | w < v}

theorem dualSign_mul_self (t : Finset α) : dualSign R t * dualSign R t = 1 := by
  rw [dualSign, ← prod_mul_distrib]
  refine prod_eq_one fun v _ => ?_
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

theorem dualSign_erase {t : Finset α} {v : α} (hv : v ∈ t) :
    dualSign R (t.erase v) * sgn R t v = dualSign R t * sgn R (insert v tᶜ) v := by
  have h1 : dualSign R t = (-1) ^ #{w | w < v} * dualSign R (t.erase v) :=
    (mul_prod_erase t _ hv).symm
  have h2 : #{w | w < v} = pos t v + pos (insert v tᶜ) v := by
    rw [pos, pos, filter_insert, ite_eq_right (lt_irrefl v), ← card_union_of_disjoint,
      ← filter_union, union_compl]
    exact disjoint_filter_filter disjoint_compl_right
  rw [h1, h2, sgn, sgn, pow_add]
  have h3 : ((-1 : R) ^ pos (insert v tᶜ) v) * (-1) ^ pos (insert v tᶜ) v = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  linear_combination (-(dualSign R (t.erase v) * (-1) ^ pos t v)) * h3

/-- The cochain `t ↦ ± x(tᶜ)` of a chain `x` of the full simplex. -/
def complDual : (Finset α →₀ R) ≃ₗ[R] (Finset α → R) where
  toFun x t := dualSign R t * x tᶜ
  map_add' x y := by ext t; simp [mul_add]
  map_smul' r x := by ext t; simp [mul_left_comm]
  invFun φ := equivFunOnFinite.symm fun s => dualSign R sᶜ * φ sᶜ
  left_inv x := by
    ext s
    simp [← mul_assoc, dualSign_mul_self]
  right_inv φ := by
    ext t
    simp [← mul_assoc, dualSign_mul_self]

theorem complDual_apply (x : Finset α →₀ R) (t : Finset α) :
    complDual R x t = dualSign R t * x tᶜ := rfl

/-- The complement exchanges the boundary and the coboundary. -/
theorem pair_complDual_bdFace (x : Finset α →₀ R) (t : Finset α) :
    pair R (complDual R x) (bdFace R t) = complDual R (bd R x) t := by
  rw [pair_bdFace, complDual_apply, bd_apply, Finset.mul_sum, ← compl_eq_univ_sdiff, compl_compl]
  refine sum_congr rfl fun v hv => ?_
  rw [complDual_apply, compl_erase, ← mul_assoc, ← mul_assoc, mul_comm (sgn R t v),
    dualSign_erase R hv]

variable {R}

omit [Fintype α] in
/-- The full simplex has no reduced homology. -/
theorem exists_bd_eq_of_card [Nonempty α] {n : ℕ} {z : Finset α →₀ R}
    (hz : supp R Set.univ n z) (hbz : bd R z = 0) :
    ∃ y, supp R Set.univ (n + 1) y ∧ bd R y = z := by
  obtain ⟨v⟩ := ‹Nonempty α›
  refine ⟨cone R v z, (supp_iff R).2 fun s hs => ?_, by rw [bd_cone_eq, hbz, map_zero, sub_zero]⟩
  obtain ⟨t, ht, hv, rfl⟩ := exists_of_cone_apply_ne_zero R hs
  exact ⟨trivial, by rw [card_insert_of_notMem hv, ((supp_iff R).1 hz t ht).2]⟩

variable {S : Set (Finset α)} {i d : ℕ}

open Classical in
/-- The part of a chain on the sets with `n` elements that are not in `S`. -/
def offPart (S : Set (Finset α)) (n : ℕ) : (Finset α →₀ R) →ₗ[R] (Finset α →₀ R) :=
  Submodule.subtype _ ∘ₗ Finsupp.restrictDom R R {s | s ∉ S ∧ #s = n}

omit [LinearOrder α] [Fintype α] in
theorem offPart_apply_of_notMem {s : Finset α} (x : Finset α →₀ R) (hs : s ∉ S) :
    offPart S #s x s = x s := by
  classical
  exact Finsupp.filter_apply_pos _ _ ⟨hs, rfl⟩

omit [LinearOrder α] [Fintype α] in
theorem offPart_apply_of_mem {s : Finset α} {n : ℕ} (x : Finset α →₀ R) (hs : s ∈ S) :
    offPart S n x s = 0 := by
  classical
  exact Finsupp.filter_apply_neg _ _ fun h => h.1 hs

omit [LinearOrder α] [Fintype α] in
theorem supp_offPart (S : Set (Finset α)) (n : ℕ) (x : Finset α →₀ R) :
    supp R Set.univ n (offPart S n x) :=
  (supp_iff R).2 fun s hs => ⟨trivial, by
    classical
    by_contra h
    exact hs (Finsupp.filter_apply_neg _ _ fun h' => h h'.2)⟩

omit [Fintype α] in
theorem supp_bd_univ {n : ℕ} {x : Finset α →₀ R} (h : supp R Set.univ (n + 1) x) :
    supp R Set.univ n (bd R x) := supp_bd R (fun _ _ _ _ => trivial) h

/-- The chain of the full simplex that corresponds to a cochain on the dual faces. -/
def dualChain (S : Set (Finset α)) (i : ℕ) (φ : Finset α → R) : Finset α →₀ R :=
  offPart S (i + 2) ((complDual R).symm φ)

variable (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (hid : i + d + 3 = Fintype.card α)

include hid in
theorem complDual_dualChain {φ : Finset α → R} {t : Finset α}
    (ht : t ∈ faces (dualFaces S) (d + 1)) :
    complDual R (dualChain S i φ) t = φ t := by
  have hc : #tᶜ = i + 2 := by rw [card_compl, ht.2]; omega
  rw [complDual_apply, dualChain, ← hc, offPart_apply_of_notMem _ ht.1, ← complDual_apply,
    LinearEquiv.apply_symm_apply]

include hS hid

theorem bd_dualChain_mem {φ : Finset α → R} (hφ : φ ∈ cocycles R (dualFaces S) d) :
    bd R (dualChain S i φ) ∈ cycles R S i := by
  refine ⟨(supp_iff R).2 fun s hs => ?_, bd_bd R _⟩
  have hcard := ((supp_iff R).1 (supp_bd_univ (supp_offPart S (i + 2) _)) s hs).2
  refine ⟨?_, hcard⟩
  by_contra hsS
  refine hs ?_
  have ht : sᶜ ∈ faces (dualFaces S) (d + 2) :=
    ⟨by rwa [dualFaces, Set.mem_ofPred_eq, compl_compl], by rw [card_compl, hcard]; omega⟩
  have h := hφ _ ht
  have h' : pair R (complDual R (dualChain S i φ)) (bdFace R sᶜ) = 0 := by
    rw [← h, pair_bdFace, pair_bdFace]
    refine sum_congr rfl fun v hv => ?_
    rw [complDual_dualChain hid]
    refine ⟨fun h => hsS (hS _ h _ ?_), by rw [card_erase_of_mem hv, ht.2]; rfl⟩
    rw [compl_erase, compl_compl]
    exact subset_insert v s
  rw [pair_complDual_bdFace, complDual_apply, compl_compl] at h'
  have h2 := congrArg (dualSign R sᶜ * ·) h'
  simpa [← mul_assoc, dualSign_mul_self] using h2

omit hS in
theorem mem_coboundaries_iff_bd_dualChain {φ : Finset α → R} :
    φ ∈ coboundaries R (dualFaces S) d ↔ bd R (dualChain S i φ) ∈ boundaries R S i := by
  have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  constructor
  · rintro ⟨ψ, hψ⟩
    set u := offPart ∅ (i + 3) ((complDual R).symm ψ) with hu
    refine ⟨dualChain S i φ - bd R u, ?_, by rw [map_sub, bd_bd, sub_zero]⟩
    refine (supp_iff R).2 fun s hs => ?_
    have hcard := ((supp_iff R).1 (Submodule.sub_mem _ (supp_offPart S (i + 2) _)
      (supp_bd_univ (supp_offPart ∅ (i + 3) ((complDual R).symm ψ)))) s hs).2
    refine ⟨?_, hcard⟩
    by_contra hsS
    refine hs ?_
    have ht : sᶜ ∈ faces (dualFaces S) (d + 1) :=
      ⟨by rwa [dualFaces, Set.mem_ofPred_eq, compl_compl], by rw [card_compl, hcard]; omega⟩
    have h1 : complDual R (bd R u) sᶜ = φ sᶜ := by
      rw [← pair_complDual_bdFace, hψ _ ht, pair_bdFace, pair_bdFace]
      refine sum_congr rfl fun v hv => ?_
      have hc : #(sᶜ.erase v)ᶜ = i + 3 := by
        rw [card_compl, card_erase_of_mem hv, ht.2]; omega
      rw [complDual_apply, hu, ← hc, offPart_apply_of_notMem _ (Set.notMem_empty _),
        ← complDual_apply, LinearEquiv.apply_symm_apply]
    have h2 := complDual_dualChain hid (φ := φ) ht
    rw [← h1, complDual_apply, complDual_apply, compl_compl] at h2
    have h3 := congrArg (dualSign R sᶜ * ·) h2
    simp only [← mul_assoc, dualSign_mul_self, one_mul] at h3
    rw [Finsupp.sub_apply, h3, sub_self]
  · rintro ⟨c, hc, hcb⟩
    obtain ⟨w, -, hw⟩ := exists_bd_eq_of_card (n := i + 2) (z := dualChain S i φ - c)
      (Submodule.sub_mem _ (supp_offPart S (i + 2) _) ((supp_iff R).2 fun s hs =>
        ⟨trivial, ((supp_iff R).1 hc s hs).2⟩)) (by rw [map_sub, hcb, sub_self])
    refine ⟨complDual R w, fun t ht => ?_⟩
    rw [pair_complDual_bdFace, hw, map_sub, Pi.sub_apply, complDual_dualChain hid ht,
      complDual_apply]
    have h0 : c tᶜ = 0 := by
      by_contra h
      exact ht.1 ((supp_iff R).1 hc _ h).1
    rw [h0, mul_zero, sub_zero]

/-- **Combinatorial Alexander duality** for a family `S` of subsets of a set with `n` elements that
contains with a set all its subsets: the reduced cohomology of the family of the complements of the
other sets, in degree `d`, is the reduced homology of `S` in degree `i`, if `i + d + 3 = n`. The
coefficient ring is arbitrary. For the degree `-1` over a field see `TopComb.Leray.acyc_dualOn_iff`.
-/
def alexanderDualityEquiv : RedCohom R (dualFaces S) d ≃ₗ[R] RedHom R S i := by
  let Φ : cocycles R (dualFaces S) d →ₗ[R] RedHom R S i :=
    homClass R S i ∘ₗ ((bd R ∘ₗ offPart S (i + 2) ∘ₗ (complDual R).symm.toLinearMap).restrict
      fun φ hφ => bd_dualChain_mem hS hid hφ)
  have hΦ : ∀ φ : cocycles R (dualFaces S) d,
      Φ φ = homClass R S i ⟨bd R (dualChain S i φ.1), bd_dualChain_mem hS hid φ.2⟩ := fun _ => rfl
  have hker : (coboundaries R (dualFaces S) d).submoduleOf (cocycles R (dualFaces S) d) =
      LinearMap.ker Φ := by
    ext φ
    rw [Submodule.submoduleOf, Submodule.mem_comap, LinearMap.mem_ker, hΦ, homClass_eq_zero_iff]
    exact mem_coboundaries_iff_bd_dualChain hid
  have hsurj : Function.Surjective Φ := by
    intro x
    obtain ⟨⟨z, hz, hbz⟩, rfl⟩ := homClass_surjective i x
    have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨x, hx, hbx⟩ := exists_bd_eq_of_card (n := i + 1) (z := z)
      ((supp_iff R).2 fun s hs => ⟨trivial, ((supp_iff R).1 hz s hs).2⟩) hbz
    refine ⟨⟨complDual R x, fun t ht => ?_⟩, ?_⟩
    · rw [pair_complDual_bdFace, hbx, complDual_apply]
      have h0 : z tᶜ = 0 := by
        by_contra h
        exact ht.1 ((supp_iff R).1 hz _ h).1
      rw [h0, mul_zero]
    · rw [hΦ, homClass_eq_iff]
      refine ⟨dualChain S i (complDual R x) - x, (supp_iff R).2 fun s hs => ?_,
        (map_sub _ _ _).trans (congrArg (bd R (dualChain S i (complDual R x)) - ·) hbx)⟩
      have hcard := ((supp_iff R).1 (Submodule.sub_mem _ (supp_offPart S (i + 2) _) hx) s hs).2
      refine ⟨?_, hcard⟩
      by_contra hsS
      refine hs ?_
      rw [dualChain, LinearEquiv.symm_apply_apply, Finsupp.sub_apply, ← hcard,
        offPart_apply_of_notMem _ hsS, sub_self]
  exact (Submodule.quotEquivOfEq _ _ hker).trans (Φ.quotKerEquivOfSurjective hsurj)

end Duality

end TopComb.SetChain

namespace TopComb

open SetChain PreAbstractSimplicialComplex

variable {α : Type*} [LinearOrder α] [Fintype α] [Nonempty α] {K : PreAbstractSimplicialComplex α}

omit [LinearOrder α] in
/-- The faces of the Alexander dual are the sets whose complement is not a face. -/
theorem mem_alexanderDual_iff_compl [DecidableEq α] (hK : univ ∉ K) {t : Finset α} :
    t ∈ augFaces K.alexanderDual ↔ tᶜ ∉ augFaces K := by
  have h : ∀ s : Finset α, (s : Set α) ∈ K.faceIdeal ↔ s ∈ augFaces K := by
    intro s
    rw [mem_faceIdeal_iff]
    constructor
    · exact fun h => s.eq_empty_or_nonempty.imp id fun hs => h hs subset_rfl
    · rintro (rfl | hs) σ hσ hσs
      · exact absurd (subset_empty.1 (coe_subset.1 hσs)) hσ.ne_empty
      · exact (K.isRelLowerSet_faces hs).2 (coe_subset.1 hσs) hσ
  rcases t.eq_empty_or_nonempty with rfl | ht
  · refine iff_of_true (.inl rfl) ?_
    rw [compl_empty]
    rintro (h0 | h0)
    · exact univ_nonempty.ne_empty h0
    · exact hK h0
  · rw [mem_augFaces_of_nonempty ht, mem_alexanderDual_iff, ← coe_compl, h]
    exact and_iff_right ht

theorem dualFaces_augFaces (hK : univ ∉ K) :
    dualFaces (augFaces K) = augFaces K.alexanderDual :=
  Set.ext fun _ => (mem_alexanderDual_iff_compl hK).symm

/-- **Combinatorial Alexander duality**: for a complex `K` on `n` vertices, which is not the full
simplex, and `i + d + 3 = n`, the reduced cohomology `H̃^d(K*; R)` of the Alexander dual is
isomorphic to the reduced homology `H̃_i(K; R)`. -/
theorem nonempty_alexanderDuality (R : Type*) [CommRing R] (hK : univ ∉ K) {i d : ℕ}
    (hid : i + d + 3 = Fintype.card α) :
    Nonempty (RedCohom R (augFaces K.alexanderDual) d ≃ₗ[R] RedHom R (augFaces K) i) := by
  rw [← dualFaces_augFaces hK]
  exact ⟨alexanderDualityEquiv augFaces_down hid⟩

/-- **Alexander duality over a field**: for a complex `K` on `n` vertices, which is not the full
simplex, and `i + d + 3 = n`, the vector spaces `H̃_i(K; k)` and `H̃_d(K*; k)` have the same
dimension. -/
theorem finrank_redHom_alexanderDual (k : Type*) [Field k] (hK : univ ∉ K) {i d : ℕ}
    (hid : i + d + 3 = Fintype.card α) :
    Module.finrank k (RedHom k (augFaces K) i) =
      Module.finrank k (RedHom k (augFaces K.alexanderDual) d) := by
  obtain ⟨e⟩ := nonempty_alexanderDuality k hK hid
  rw [← e.finrank_eq, (redCohomDualEquiv augFaces_down d).finrank_eq, Subspace.dual_finrank_eq]

end TopComb
