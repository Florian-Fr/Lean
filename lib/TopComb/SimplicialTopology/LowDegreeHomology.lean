module

public import TopComb.LinAlg.EquivOfKerEq
public import TopComb.PosetFibers.HomologyFiber
public import TopComb.Simplicial.Homology.Join
public import TopComb.Simplicial.VertexComponents

/-!
# Simplicial homology in degree zero

Let `K` be a simplicial complex with an ordered set of vertices and `R` a commutative ring. The
chains of degree `0` modulo the boundaries of the chains of degree `1` are the free module on the
components of the graph of vertices and edges of `K`, and the reduced homology `H̃_0(K; R)` is the
submodule of the elements with coefficient sum `0`.

* `chainsModBoundariesEquiv`: `C_0(K) / ∂ C_1(K) ≃ₗ[R] (Components K →₀ R)`.
* `redHomZeroEquiv`: `H̃_0(K; R)` is the kernel of the sum of the coefficients.
* `redHomZeroProdEquiv`: for a nonempty complex `H̃_0(K; R) × R ≃ₗ[R] C_0(K) / ∂ C_1(K)`.
* `finrank_redHom_zero_add_one`: the rank of `H̃_0(K; R)` is one less than the number of components.
* `subsingleton_redHom_of_card_le`: the reduced homology vanishes above the dimension.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, 1995, (9.11).
-/

@[expose] public section

noncomputable section

open Finset Finsupp
open TopComb.SetChain TopComb.VertexComponents

namespace TopComb.SimplicialTopology

variable {V : Type*} [LinearOrder V] (R : Type*) [CommRing R] (K : AbstractSimplicialComplex V)

/-- The nonempty faces of `K` together with the empty set. -/
local notation "𝓕" => augFaces K.toPreAbstractSimplicialComplex

omit [LinearOrder V] in
theorem singleton_mem_faces_augFaces (v : V) : {v} ∈ faces 𝓕 1 :=
  ⟨.inr (K.singleton_mem v), card_singleton v⟩

/-! ### The component of a chain of vertices -/

/-- The linear map from chains to the free module on the components that sends a vertex to its
component. -/
def componentSum : (Finset V →₀ R) →ₗ[R] (Components K →₀ R) :=
  linearCombination R fun s => ∑ v ∈ s, single (ofVertex K v) 1

@[simp]
theorem componentSum_single (v : V) (a : R) :
    componentSum R K (single {v} a) = single (ofVertex K v) a := by
  simp [componentSum]

theorem componentSum_bd {c : Finset V →₀ R} (hc : supp R 𝓕 2 c) :
    componentSum R K (bd R c) = 0 := by
  classical
  suffices h : Finsupp.supported R R (faces 𝓕 2) ≤
      LinearMap.ker (componentSum R K ∘ₗ bd R) from h hc
  rw [Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨s, ⟨hs, hc⟩, rfl⟩
  have hsK : s ∈ K := by
    rcases hs with rfl | hs
    · simp at hc
    · exact hs
  have key (a b : V) (hab : a < b) (h : ({a, b} : Finset V) ∈ K) :
      componentSum R K (bd R (single {a, b} 1)) = 0 := by
    rw [bd_single_one, bdFace_pair R hab, map_sub, componentSum_single, componentSum_single,
      show ofVertex K a = ofVertex K b from Quot.sound h, sub_self]
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hc
  rcases hab.lt_or_gt with h | h
  · exact key a b h hsK
  · rw [pair_comm] at hsK ⊢
    exact key b a h hsK

theorem single_sub_single_mem_boundaries {v w : V} (h : ofVertex K v = ofVertex K w) :
    single ({v} : Finset V) (1 : R) - single {w} 1 ∈ boundaries R 𝓕 0 := by
  have key (a b : V) (h : ({a, b} : Finset V) ∈ K) (hab : a < b) :
      single ({b} : Finset V) (1 : R) - single {a} 1 ∈ boundaries R 𝓕 0 :=
    ⟨single {a, b} 1, Finsupp.single_mem_supported R _ ⟨.inr h, card_pair hab.ne⟩, by
      rw [bd_single_one, bdFace_pair R hab]⟩
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel a b h =>
    rcases lt_trichotomy a b with hab | rfl | hab
    · rw [← neg_sub]
      exact neg_mem (key a b h hab)
    · rw [sub_self]
      exact zero_mem _
    · exact key b a (by rwa [pair_comm]) hab
  | refl a => rw [sub_self]; exact zero_mem _
  | symm a b _ ih =>
    rw [← neg_sub]
    exact neg_mem ih
  | trans a b c h₁ h₂ ih₁ ih₂ =>
    rw [← sub_add_sub_cancel _ (single {b} 1)]
    exact add_mem ih₁ ih₂

/-- A linear section of `componentSum` that chooses a vertex in every component. -/
def componentSection : (Components K →₀ R) →ₗ[R] (Finset V →₀ R) :=
  linearCombination R fun c => single {Quot.out c} 1

theorem componentSum_componentSection (x : Components K →₀ R) :
    componentSum R K (componentSection R K x) = x := by
  suffices h : componentSum R K ∘ₗ componentSection R K = LinearMap.id from
    LinearMap.congr_fun h x
  refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
  have h : ofVertex K (Quot.out c) = c := Quot.out_eq c
  simp [componentSection, h]

theorem supp_componentSection (x : Components K →₀ R) : supp R 𝓕 1 (componentSection R K x) := by
  rw [componentSection, linearCombination_apply]
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _
    (Finsupp.single_mem_supported R _ (singleton_mem_faces_augFaces K _))

theorem sub_componentSection_mem_boundaries {x : Finset V →₀ R} (hx : supp R 𝓕 1 x) :
    x - componentSection R K (componentSum R K x) ∈ boundaries R 𝓕 0 := by
  suffices h : Finsupp.supported R R (faces 𝓕 1) ≤ (boundaries R 𝓕 0).comap
      (LinearMap.id - componentSection R K ∘ₗ componentSum R K) from h hx
  rw [Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨s, ⟨-, hc⟩, rfl⟩
  obtain ⟨v, rfl⟩ := card_eq_one.1 hc
  have h := single_sub_single_mem_boundaries R K (v := v) (w := Quot.out (ofVertex K v))
    (Quot.out_eq (ofVertex K v)).symm
  simpa [componentSection] using h

theorem componentSum_eq_zero_iff {x : Finset V →₀ R} (hx : supp R 𝓕 1 x) :
    componentSum R K x = 0 ↔ x ∈ boundaries R 𝓕 0 := by
  constructor
  · intro h
    simpa [h] using sub_componentSection_mem_boundaries R K hx
  · rintro ⟨c, hc, rfl⟩
    exact componentSum_bd R K hc

/-- The sum of the coefficients. -/
def coefficientSum (ι : Type*) : (ι →₀ R) →ₗ[R] R := linearCombination R fun _ => 1

@[simp]
theorem coefficientSum_single {ι : Type*} (i : ι) (a : R) :
    coefficientSum R ι (single i a) = a := by
  simp [coefficientSum]

theorem bd_eq_coefficientSum {x : Finset V →₀ R} (hx : supp R 𝓕 1 x) :
    bd R x = single ∅ (coefficientSum R _ (componentSum R K x)) := by
  suffices h : Finsupp.supported R R (faces 𝓕 1) ≤ LinearMap.ker
      (bd R - lsingle ∅ ∘ₗ coefficientSum R _ ∘ₗ componentSum R K) by
    exact sub_eq_zero.1 (LinearMap.mem_ker.1 (h hx))
  rw [Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨s, ⟨-, hc⟩, rfl⟩
  obtain ⟨v, rfl⟩ := card_eq_one.1 hc
  have h : sgn R {v} v = 1 := by simp [sgn, pos, filter_singleton]
  simp [bd_single_one, bdFace, h]

theorem bd_eq_zero_iff_coefficientSum {x : Finset V →₀ R} (hx : supp R 𝓕 1 x) :
    bd R x = 0 ↔ coefficientSum R _ (componentSum R K x) = 0 := by
  rw [bd_eq_coefficientSum R K hx, single_eq_zero]

/-! ### Homology in degree zero -/

/-- The module of the chains of degree `0` of `K` modulo the boundaries of the chains of
degree `1`: the homology `H_0(K; R)`. -/
abbrev ChainsModBoundaries : Type _ :=
  ↥((Finsupp.supported R R (faces 𝓕 1)).map (boundaries R 𝓕 0).mkQ)

/-- The class of a chain of vertices modulo the boundaries. -/
def vertexChainClass : Finsupp.supported R R (faces 𝓕 1) →ₗ[R] ChainsModBoundaries R K :=
  (boundaries R 𝓕 0).mkQ.submoduleMap (Finsupp.supported R R (faces 𝓕 1))

/-- The component sum on the chains of vertices. -/
def vertexComponentSum : Finsupp.supported R R (faces 𝓕 1) →ₗ[R] (Components K →₀ R) :=
  (componentSum R K).domRestrict (Finsupp.supported R R (faces 𝓕 1))

theorem vertexComponentSum_surjective : Function.Surjective (vertexComponentSum R K) := fun x =>
  ⟨⟨_, supp_componentSection R K x⟩, componentSum_componentSection R K x⟩

theorem ker_vertexChainClass :
    LinearMap.ker (vertexChainClass R K) = LinearMap.ker (vertexComponentSum R K) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  refine Iff.trans ?_ (componentSum_eq_zero_iff R K x.2).symm
  rw [← Submodule.Quotient.mk_eq_zero]
  exact Subtype.ext_iff

/-- **The homology in degree zero.** The module `C_0(K) / ∂ C_1(K)` is free on the components. -/
def chainsModBoundariesEquiv : ChainsModBoundaries R K ≃ₗ[R] (Components K →₀ R) :=
  equivOfKerEq (Z := Finsupp.supported R R (faces 𝓕 1)) (V := ChainsModBoundaries R K)
    (V' := Components K →₀ R) (vertexChainClass R K) (vertexComponentSum R K)
    (LinearMap.submoduleMap_surjective _ _)
    (vertexComponentSum_surjective R K)
    (ker_vertexChainClass R K)

/-- The component sum on the cycles of degree `0`. -/
def cycleComponentSum :
    cycles R 𝓕 0 →ₗ[R] LinearMap.ker (coefficientSum R (Components K)) :=
  LinearMap.codRestrict _ ((componentSum R K).domRestrict (cycles R 𝓕 0)) fun x =>
    LinearMap.mem_ker.2 ((bd_eq_zero_iff_coefficientSum R K x.2.1).1 x.2.2)

theorem cycleComponentSum_surjective : Function.Surjective (cycleComponentSum R K) := fun x =>
  ⟨⟨componentSection R K x.1, supp_componentSection R K _,
    (bd_eq_zero_iff_coefficientSum R K (supp_componentSection R K _)).2 (by
      rw [componentSum_componentSection]; exact x.2)⟩,
    Subtype.ext (componentSum_componentSection R K x.1)⟩

theorem ker_homClass_eq_ker_cycleComponentSum :
    LinearMap.ker (homClass R 𝓕 0) = LinearMap.ker (cycleComponentSum R K) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, homClass_eq_zero_iff,
    ← componentSum_eq_zero_iff R K x.2.1]
  exact (Subtype.ext_iff (a1 := cycleComponentSum R K x) (a2 := 0)).symm

/-- **The reduced homology in degree zero.** The module `H̃_0(K; R)` is the kernel of the sum of the
coefficients on the free module on the components. -/
def redHomZeroEquiv : RedHom R 𝓕 0 ≃ₗ[R] LinearMap.ker (coefficientSum R (Components K)) :=
  equivOfKerEq (Z := cycles R 𝓕 0) (V := RedHom R 𝓕 0)
    (V' := LinearMap.ker (coefficientSum R (Components K))) (homClass R 𝓕 0) (cycleComponentSum R K)
    (homClass_surjective 0) (cycleComponentSum_surjective R K)
    (ker_homClass_eq_ker_cycleComponentSum R K)

/-- The free module on a nonempty type is the sum of the kernel of the sum of the coefficients and
the module generated by a basis element. -/
def kerCoefficientSumProdEquiv {ι : Type*} (i : ι) :
    (LinearMap.ker (coefficientSum R ι) × R) ≃ₗ[R] (ι →₀ R) where
  toFun x := x.1.1 + single i x.2
  map_add' x y := by
    simp only [Prod.fst_add, Submodule.coe_add, Prod.snd_add, single_add]
    abel
  map_smul' r x := by simp [smul_add]
  invFun y := (⟨y - single i (coefficientSum R ι y), by simp⟩, coefficientSum R ι y)
  left_inv x := by
    have h : coefficientSum R ι x.1.1 = 0 := x.1.2
    refine Prod.ext (Subtype.ext ?_) ?_ <;> simp [h]
  right_inv y := by simp

/-- **Homology and reduced homology in degree zero.** For a nonempty complex the sum of the reduced
homology `H̃_0(K; R)` and `R` is the homology `C_0(K) / ∂ C_1(K)`. -/
def redHomZeroProdEquiv (v : V) : (RedHom R 𝓕 0 × R) ≃ₗ[R] ChainsModBoundaries R K :=
  ((redHomZeroEquiv R K).prodCongr (LinearEquiv.refl R R)).trans
    ((kerCoefficientSumProdEquiv R (ofVertex K v)).trans (chainsModBoundariesEquiv R K).symm)

/-- For a nonempty complex the reduced homology `H̃_0(K; R)` is free on the components other than a
chosen one. -/
theorem nonempty_redHom_zero_equiv (v : V) :
    Nonempty (RedHom R 𝓕 0 ≃ₗ[R] ({c : Components K // c ≠ ofVertex K v} →₀ R)) := by
  classical
  let i := ofVertex K v
  let f : LinearMap.ker (coefficientSum R (Components K)) →ₗ[R] ({c // c ≠ i} →₀ R) :=
    (lsubtypeDomain {c | c ≠ i}) ∘ₗ Submodule.subtype _
  refine ⟨(redHomZeroEquiv R K).trans (LinearEquiv.ofBijective f ⟨?_, fun y => ?_⟩)⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    have h1 : x - y = single i ((x - y) i) := by
      ext c
      by_cases hc : c = i
      · rw [hc, single_eq_same]
      · rw [single_eq_of_ne hc, Finsupp.sub_apply, sub_eq_zero]
        exact DFunLike.congr_fun h ⟨c, hc⟩
    have h2 : coefficientSum R (Components K) (x - y) = 0 := by
      rw [map_sub, LinearMap.mem_ker.1 hx, LinearMap.mem_ker.1 hy, sub_zero]
    rw [h1, coefficientSum_single] at h2
    rw [h2, single_zero, sub_eq_zero] at h1
    exact Subtype.ext h1
  · let z := y.embDomain (Function.Embedding.subtype _)
    refine ⟨⟨z - single i (coefficientSum R _ z), by simp⟩, ?_⟩
    ext c
    have h1 : z c.1 = y c := embDomain_apply_self (Function.Embedding.subtype _) y c
    change (z - single i (coefficientSum R _ z)) c.1 = _
    rw [Finsupp.sub_apply, h1, single_eq_of_ne c.2, sub_zero]

/-- The rank of `H̃_0(K; R)` is one less than the number of components of a nonempty complex. -/
theorem finrank_redHom_zero_add_one [Nontrivial R] [Finite (Components K)] [Nonempty V] :
    Module.finrank R (RedHom R 𝓕 0) + 1 = Nat.card (Components K) := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨e⟩ := nonempty_redHom_zero_equiv R K v
  have := Fintype.ofFinite (Components K)
  rw [e.finrank_eq, Module.finrank_finsupp_self, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have : 0 < Fintype.card (Components K) := Fintype.card_pos_iff.2 ⟨ofVertex K v⟩
  omega

omit K in
/-- The reduced homology vanishes in the degrees above the dimension. -/
theorem subsingleton_redHom_of_card_le {S : Set (Finset V)} {d : ℕ}
    (hS : ∀ s ∈ S, s.card ≤ d) : Subsingleton (RedHom R S d) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨z, rfl⟩ := homClass_surjective d x
  have hz : z = 0 := by
    refine Subtype.ext (Finsupp.ext fun s => ?_)
    by_contra h
    have := (supp_iff R).1 z.2.1 s h
    have := hS s this.1
    omega
  rw [hz, map_zero]

end TopComb.SimplicialTopology
