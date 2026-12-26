module

public import TopComb.MomentAngleRing.Criterion
public import TopComb.MomentAngleTor.KoszulProducts
public import TopComb.MomentAngleTor.TorComparison

/-!
# Vanishing products in `Tor` and in the cohomology

The cohomology of the Koszul algebra of the face ring has two gradings: by the number `i` of the
exterior generators, which gives the groups `Tor_i(R[K], R)`, and by the degree `n`, which gives the
cohomology of the moment-angle complex `Z_K`. The sum of the parts with `i > 0` is the sum of the
parts with `n > 0`. Hence the products of the groups `Tor_i(R[K], R)`, `i > 0`, vanish if and only
if the products of the cohomology classes of positive degree of `Z_K` vanish.

## Main definitions and statements

* `TopComb.MomentAngleTor.iSup_exteriorDegree_eq`: the two sums agree.
* `TopComb.MomentAngleTor.forall_tor_mul_eq_zero_iff`: **the vanishing of the products**.
* `TopComb.MomentAngleTor.forall_tor_mul_eq_zero_iff_join`: the criterion by the joins, for fields.
* `TopComb.MomentAngleTor.exists_tor_mul_ne_zero_polygon`: polygons with at least four vertices have
  a nonzero product.

## References

* V. M. Buchstaber, T. E. Panov, *Toric topology*, arXiv:1210.2368, Chapter 4.
-/

@[expose] public section

noncomputable section

open Finset TopComb.FaceRing TopComb.SetChain TopComb.PolyhedralProducts
  TopComb.MomentAngleRing PreAbstractSimplicialComplex TauCeti

namespace TopComb.MomentAngleTor

/-! ### Linear algebra -/

section Algebra

variable {R A : Type*} [CommRing R] {κ : Type*}

/-- An element of a member of an independent family of submodules that is a sum of elements of other
members is the sum of those terms that lie in this member. -/
theorem eq_sum_filter_of_iSupIndep [DecidableEq κ] [AddCommGroup A] [Module R A]
    {W : κ → Submodule R A} (hW : iSupIndep W) {T : Type*} (t : Finset T) (f : T → κ) {s : T → A}
    (hs : ∀ a ∈ t, s a ∈ W (f a)) {k : κ} (hx : ∑ a ∈ t, s a ∈ W k) :
    ∑ a ∈ t, s a = ∑ a ∈ t with f a = k, s a := by
  classical
  have h := (iSupIndep_iff_finsetSum_eq_imp_eq W).mp hW (insert k (t.image f))
    (fun l => ∑ a ∈ t with f a = l, s a) (fun l => if l = k then ∑ a ∈ t, s a else 0)
    (fun l _ => ⟨Submodule.sum_mem _ fun a ha => by
        have h := mem_filter.mp ha
        exact h.2 ▸ hs a h.1, by
      split_ifs with h
      · exact h ▸ hx
      · exact Submodule.zero_mem _⟩)
    (by
      rw [sum_ite_eq', ite_eq_left (mem_insert_self k _)]
      exact sum_fiberwise_of_maps_to (fun a ha => mem_insert_of_mem (mem_image_of_mem f ha)) s)
    k (mem_insert_self k _)
  exact ((ite_eq_left rfl).symm.trans h.symm)

/-- An element of a member of an independent family of submodules that is a sum of elements of other
members lies in every submodule that contains those terms that lie in this member. -/
theorem mem_of_iSupIndep [AddCommGroup A] [Module R A] {W : κ → Submodule R A}
    (hW : iSupIndep W) {T : Type*} (t : Finset T) (f : T → κ) (s : T → A)
    (hs : ∀ a, s a ∈ W (f a)) {k : κ} {P : Submodule R A} (h : ∀ a, f a = k → s a ∈ P) {c : A}
    (hsum : ∑ a ∈ t, s a = c) (hx : c ∈ W k) : c ∈ P := by
  classical
  subst hsum
  rw [eq_sum_filter_of_iSupIndep hW t f (fun a _ => hs a) hx]
  exact Submodule.sum_mem _ fun a ha => h a (mem_filter.mp ha).2

/-- Independence of a family of submodules can be tested after an isomorphism. -/
theorem iSupIndep_of_map_eq {B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (e : A ≃ₗ[R] B) {P : κ → Submodule R A} {V : κ → Submodule R B} (hV : iSupIndep V)
    (h : ∀ k, (P k).map e.toLinearMap = V k) : iSupIndep P := by
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mpr fun s v hv h₀ k hk => ?_
  refine e.map_eq_zero_iff.mp ((iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hV s
    (fun l => e (v l)) (fun l hl => h l ▸ ⟨v l, hv l hl, rfl⟩) ?_ k hk)
  rw [← map_sum, h₀, map_zero]

/-- Products vanish on the members of a family of submodules if and only if they vanish on the
sum. -/
theorem forall_mul_eq_zero_iff_iSup [Ring A] [Algebra R A] (W : ℕ → Submodule R A) :
    (∀ i j, 0 < i → 0 < j → ∀ x ∈ W i, ∀ y ∈ W j, x * y = 0) ↔
      ∀ x ∈ ⨆ i, ⨆ _ : 0 < i, W i, ∀ y ∈ ⨆ i, ⨆ _ : 0 < i, W i, x * y = 0 := by
  constructor
  · intro h
    have h₁ : (⨆ i, ⨆ _ : 0 < i, W i) * (⨆ i, ⨆ _ : 0 < i, W i) ≤ ⊥ := by
      simp only [Submodule.iSup_mul, Submodule.mul_iSup]
      refine iSup_le fun i => iSup_le fun hi => iSup_le fun j => iSup_le fun hj => ?_
      exact Submodule.mul_le.mpr fun x hx y hy => (Submodule.mem_bot R).mpr
        (h j i hj hi x hx y hy)
    exact fun x hx y hy => (Submodule.mem_bot R).mp (h₁ (Submodule.mul_mem_mul hx hy))
  · exact fun h i j hi hj x hx y hy => h x (Submodule.mem_iSup_of_mem i
      (Submodule.mem_iSup_of_mem hi hx)) y (Submodule.mem_iSup_of_mem j
        (Submodule.mem_iSup_of_mem hj hy))

end Algebra

/-! ### The two gradings -/

section Gradings

variable {ι : Type} [LinearOrder ι] [Fintype ι] {R : Type} [CommRing R]
  {K : PreAbstractSimplicialComplex ι} {J : Finset ι} {j : ℕ}

theorem koszulStrandClass_mem_degree (φ : cocyclesOfCard R (restrictFaces K J) j) :
    koszulStrandClass R K J j φ ∈ koszulPart R K monomialDegree (j + #J) :=
  ((range_koszulStrandClass (R := R) (K := K) J j).le ⟨φ, rfl⟩).2

theorem koszulStrandClass_mem_exteriorDegree (φ : cocyclesOfCard R (restrictFaces K J) j) :
    koszulStrandClass R K J j φ ∈ koszulPart R K exteriorDegree (#J - j) := by
  rw [koszulStrandClass_eq_cls]
  refine mem_koszulPart.mpr ⟨_, fun α m h => ?_, _, rfl⟩
  rw [coefs_strandPolynomial]
  refine ite_eq_right_iff.mpr fun _ => ite_eq_right fun h₂ => h ?_
  have := card_sdiff_of_subset h₂.1
  have := card_le_card h₂.1
  rw [exteriorDegree]
  omega

/-- The top cochains of the strand of a nonempty set `J` are coboundaries. -/
theorem koszulStrandClass_eq_zero_of_card_le (hj : #J ≤ j) (h₀ : 0 < j)
    (φ : cocyclesOfCard R (restrictFaces K J) j) : koszulStrandClass R K J j φ = 0 := by
  refine (koszulStrandClass_eq_zero_iff φ).mpr ?_
  rcases J.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · refine ⟨0, ?_⟩
    rintro ρ ⟨⟨-, hρ⟩, hc⟩
    have := card_le_card hρ
    rw [card_empty] at this
    omega
  · refine ⟨fun σ => if σ = J.erase i then sgn R J i * φ.1 J else 0, ?_⟩
    rintro ρ ⟨⟨-, hρ⟩, hc⟩
    obtain rfl : ρ = J := eq_of_subset_of_card_le hρ (by omega)
    rw [pair_bdFace, sum_eq_single i]
    · rw [ite_eq_left rfl, ← mul_assoc, sgn, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]
    · intro v hv hvi
      rw [ite_eq_right, mul_zero]
      intro h
      have : v ∈ ρ.erase i := mem_erase.mpr ⟨hvi, hv⟩
      rw [← h] at this
      exact notMem_erase v ρ this
    · exact fun h => absurd hi h

/-- Every class is a sum of the classes of simplicial cocycles. -/
theorem exists_sum_koszulStrandClass (c : (faceKoszulDG R K).Cohomology) :
    ∃ φ : ∀ (J : Finset ι) (j : ℕ), cocyclesOfCard R (restrictFaces K J) j,
      ∑ a ∈ (univ : Finset (Finset ι)) ×ˢ range (Fintype.card ι + 1),
        koszulStrandClass R K a.1 a.2 (φ a.1 a.2) = c := by
  obtain ⟨φ, hφ⟩ := exists_sum_strandClass (koszulCohomologyEquiv R K c)
  let e : CohomologyRing R (TopCat.of (momentAngleComplex K)) →ₗ[R] (faceKoszulDG R K).Cohomology :=
    (koszulCohomologyEquiv R K).symm.toLinearMap
  have h (J : Finset ι) (j : ℕ) :
      koszulStrandClass R K J j (φ J j) = e (strandClass R K J j (φ J j)) := rfl
  refine ⟨φ, ?_⟩
  simp only [h]
  rw [← map_sum, sum_product, hφ]
  exact (koszulCohomologyEquiv R K).symm_apply_apply c

variable (R K) in
theorem iSupIndep_koszulPart_degree : iSupIndep (koszulPart R K monomialDegree) :=
  iSupIndep_of_map_eq (koszulCohomologyEquiv R K).toLinearEquiv
    (iSupIndep_range_cohomologyOf (R := R) (TopCat.of (momentAngleComplex K)))
    map_koszulPart_degree

variable (R K) in
/-- **The ideal of `Tor`**: the sum of the parts with a positive number of exterior generators is
the sum of the parts of positive degree. -/
theorem iSup_exteriorDegree_eq : ⨆ i, ⨆ _ : 0 < i, koszulPart R K exteriorDegree i =
    ⨆ n, ⨆ _ : 0 < n, koszulPart R K monomialDegree n := by
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun hi => fun c hc => ?_
    obtain ⟨φ, hφ⟩ := exists_sum_koszulStrandClass c
    refine mem_of_iSupIndep (isInternal_koszulPart_exteriorDegree R K).submodule_iSupIndep _
      (fun a : Finset ι × ℕ => #a.1 - a.2) _
      (fun a => koszulStrandClass_mem_exteriorDegree (φ a.1 a.2)) (fun a h => ?_) hφ hc
    exact Submodule.mem_iSup_of_mem (a.2 + #a.1) (Submodule.mem_iSup_of_mem (by omega)
      (koszulStrandClass_mem_degree (φ a.1 a.2)))
  · refine iSup_le fun n => iSup_le fun hn => fun c hc => ?_
    obtain ⟨φ, hφ⟩ := exists_sum_koszulStrandClass c
    refine mem_of_iSupIndep (iSupIndep_koszulPart_degree R K) _
      (fun a : Finset ι × ℕ => a.2 + #a.1) _
      (fun a => koszulStrandClass_mem_degree (φ a.1 a.2)) (fun a h => ?_) hφ hc
    by_cases hj : #a.1 ≤ a.2
    · have h₀ := koszulStrandClass_eq_zero_of_card_le hj (by omega) (φ a.1 a.2)
      exact h₀ ▸ Submodule.zero_mem _
    · exact Submodule.mem_iSup_of_mem (#a.1 - a.2) (Submodule.mem_iSup_of_mem (by omega)
        (koszulStrandClass_mem_exteriorDegree (φ a.1 a.2)))

end Gradings

/-! ### Vanishing products -/

variable {ι : Type} [LinearOrder ι] [Fintype ι]

/-- **Vanishing products.** The products of the groups `Tor_i(R[K], R)`, `i > 0`, vanish if and only
if the products of the classes of positive degree in the cohomology ring of the moment-angle complex
vanish, over every commutative ring `R`. Here `Tor_i(R[K], R)` is the part of the cohomology of the
Koszul algebra for `i` exterior generators, see `TopComb.MomentAngleTor.torEquivKoszulPart`. -/
theorem forall_tor_mul_eq_zero_iff (R : Type) [CommRing R] (K : PreAbstractSimplicialComplex ι) :
    (∀ i j, 0 < i → 0 < j → ∀ x ∈ koszulPart R K exteriorDegree i,
      ∀ y ∈ koszulPart R K exteriorDegree j, x * y = 0) ↔
    ∀ p q, 0 < p → 0 < q → ∀ (y : CohomologyGroup R (TopCat.of (momentAngleComplex K)) p)
      (z : CohomologyGroup R (TopCat.of (momentAngleComplex K)) q),
        cohomologyOf p y * cohomologyOf q z = 0 := by
  rw [forall_mul_eq_zero_iff_iSup, iSup_exteriorDegree_eq, ← forall_mul_eq_zero_iff_iSup]
  let e := koszulCohomologyEquiv R K
  constructor
  · intro h p q hp hq y z
    obtain ⟨y', hy, hy'⟩ := (map_koszulPart_degree (R := R) (K := K) p).ge ⟨y, rfl⟩
    obtain ⟨z', hz, hz'⟩ := (map_koszulPart_degree (R := R) (K := K) q).ge ⟨z, rfl⟩
    rw [← hy', ← hz']
    refine (map_mul e y' z').symm.trans ?_
    rw [h p q hp hq y' hy z' hz, map_zero]
  · intro h p q hp hq x hx y hy
    obtain ⟨x', hx'⟩ := (map_koszulPart_degree (R := R) (K := K) p).le ⟨x, hx, rfl⟩
    obtain ⟨y', hy'⟩ := (map_koszulPart_degree (R := R) (K := K) q).le ⟨y, hy, rfl⟩
    have h₁ : e (x * y) = 0 := (map_mul e x y).trans
      ((congrArg₂ (· * ·) hx' hy').symm.trans (h p q hp hq x' y'))
    exact e.toLinearEquiv.map_eq_zero_iff.mp h₁

/-- **The criterion by the joins**, over a field: the products of the groups `Tor_i(F[K], F)`,
`i > 0`, vanish if and only if for all nonempty disjoint sets `I` and `J` of vertices the
restriction from the join of `K_I` and `K_J` to `K_{I ∪ J}` is zero in reduced cohomology. -/
theorem forall_tor_mul_eq_zero_iff_join (F : Type) [Field F]
    (K : PreAbstractSimplicialComplex ι) :
    (∀ i j, 0 < i → 0 < j → ∀ x ∈ koszulPart F K exteriorDegree i,
      ∀ y ∈ koszulPart F K exteriorDegree j, x * y = 0) ↔
    ∀ I J : Finset ι, I.Nonempty → J.Nonempty → Disjoint I J → ∀ j,
      augmentedMap F (fullSubcomplexOn_mono (le_partialJoin K I J) (I ∪ J)) j = 0 :=
  (forall_tor_mul_eq_zero_iff F K).trans (forall_mul_eq_zero_iff F K)

/-- **Example: polygons.** For the boundary of a polygon with `m + 3 ≥ 4` vertices and every field
`F` there are elements of positive degree in `Tor(F[K], F)` with a nonzero product. -/
theorem exists_tor_mul_ne_zero_polygon (F : Type) [Field F] {m : ℕ} (hm : 0 < m) :
    ∃ i j, 0 < i ∧ 0 < j ∧ ∃ x ∈ koszulPart F (polygon m) exteriorDegree i,
      ∃ y ∈ koszulPart F (polygon m) exteriorDegree j, x * y ≠ 0 := by
  by_contra! h
  obtain ⟨y, z, hyz⟩ := exists_mul_ne_zero_polygon F hm
  exact hyz ((forall_tor_mul_eq_zero_iff F (polygon m)).mp h 3 (m + 2) (by omega) (by omega) y z)

end TopComb.MomentAngleTor
