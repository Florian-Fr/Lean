module

public import Mathlib.Algebra.Homology.Embedding.Restriction
public import TopComb.Hom.CellularCohomology
public import TopComb.HomPlus.Cochains
public import TopComb.SerreSecondPage.Pages

/-!
# Cochains with full support and the cochains of `Hom(T, G)`

Let `L` be a complex of joins of simplices with factors indexed by `V`, for example `Hom₊(r, s)`.
The cells with support `V` are the cells of a complex of products of simplices,
`JoinComplex.fullCells L`; for `Hom₊(r, s)` this is `Hom(r, s)`. A cell with `n + 1` vertices of `L`
has dimension `n + 1 - |V|` as a product of simplices.

The cochains of `L` that vanish on all cells whose support is not `V` form a complex, the relative
cochains `JoinComplex.fullCochains R L M`. The standard orientation of a simplex `∗ η x` given by
the lexicographic order of the vertices and the orientation of the product `∏ η x` have different
incidence numbers. They are related by the signs `(-1)^{c(η)}`, where `c(η)` is the sum of the
numbers `|η v|` over all `v ∈ V` at even positions, the positions being counted from `1`
(`JoinComplex.evenCard`, `JoinComplex.neg_one_pow_evenCard_mul`).

* `JoinComplex.rho R L M i`: the map that sends a cochain `f` of `L` in degree `i + k` to the
  cochain `η ↦ (-1)^{c(η)} f(η)` of the complex of products, where `|V| = k + 1`.
* `JoinComplex.rho_coboundary`: it commutes with the coboundaries on the cochains with full support.
* `JoinComplex.rhoIso`: the isomorphism of cochain complexes; the source is the complex of the
  cochains with full support, shifted by `|V| - 1`, without a change of the sign of the
  differential.
* `JoinComplex.fullHomologyEquiv`: the isomorphism of the cohomology modules.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.6.1,
  pp. 369–370.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory

namespace TopComb.JoinComplex

/-! ### Cells with full support -/

section Cells

variable {V W : Type*}

/-- The functions whose support is not all of `V`. -/
def properSupport (V W : Type*) [Fintype V] : JoinComplex V W where
  carrier := {η | supp η ≠ univ}
  lower' _ _ h hη hθ := hη (univ_subset_iff.1 (hθ ▸ supp_mono h))

theorem mem_properSupport [Fintype V] {η : V → Finset W} :
    η ∈ properSupport V W ↔ supp η ≠ univ := Iff.rfl

theorem not_mem_properSupport_iff [Fintype V] {η : V → Finset W} :
    η ∉ properSupport V W ↔ ∀ v, (η v).Nonempty := by
  rw [mem_properSupport, not_not, supp_eq_univ_iff]

/-- The cells of `L` with support `V`, as a complex of products of simplices. -/
def fullCells (L : JoinComplex V W) : ProductComplex V W where
  carrier := {η | (fun v => (η v).1) ∈ L}
  lower' _ _ h hη := L.lower h hη

@[simp] theorem mem_fullCells {L : JoinComplex V W} {η : V → NonemptyFinset W} :
    η ∈ L.fullCells ↔ (fun v => (η v).1) ∈ L := Iff.rfl

/-- The cells of `Hom₊(r, s)` with support `V` are the cells of `Hom(r, s)`. -/
theorem fullCells_homPlusCells (r : V → V → Prop) (s : W → W → Prop) :
    (homPlusCells r s).fullCells = homCells r s := rfl

/-- The number of vertices of the join is the dimension of the product, plus the number of the
factors. -/
theorem size_coe [Fintype V] (η : V → NonemptyFinset W) :
    size (fun v => (η v).1) = ProductComplex.dim η + Fintype.card V := by
  rw [size, ProductComplex.dim, ← card_univ, card_eq_sum_ones, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => (Nat.sub_add_cancel (η v).2.card_pos).symm

theorem coe_notMem_properSupport [Fintype V] (η : V → NonemptyFinset W) :
    (fun v => (η v).1) ∉ properSupport V W := not_mem_properSupport_iff.2 fun v => (η v).2

end Cells

universe u

/-! ### Signs -/

section Signs

variable {V W : Type u} [Fintype V] [LinearOrder V]

/-- The number `c(η)`: the sum of the numbers `|η v|` over the elements `v ∈ V` at even positions.
The positions are counted from `1`, so that the position of `v` is `|{u | u < v}| + 1`. -/
def evenCard (η : V → Finset W) : ℕ := ∑ v with Even (#{u | u < v} + 1), #(η v)

variable [LinearOrder W]

theorem evenCard_eraseAt {η : V → Finset W} {v : V} {w : W} (hw : w ∈ η v) :
    evenCard (eraseAt η v w) + (if Even (#{u | u < v} + 1) then 1 else 0) = evenCard η := by
  unfold evenCard
  split_ifs with h
  · have hv : v ∈ ({v | Even (#{u | u < v} + 1)} : Finset V) := mem_filter.2 ⟨mem_univ _, h⟩
    rw [← add_sum_erase _ _ hv, ← add_sum_erase _ (fun u => #(η u)) hv,
      sum_congr rfl fun u hu => by rw [eraseAt_of_ne (ne_of_mem_erase hu)], eraseAt_self,
      add_right_comm, card_erase_add_one hw]
  · rw [add_zero]
    refine sum_congr rfl fun u hu => ?_
    rw [eraseAt_of_ne]
    rintro rfl
    exact h (mem_filter.1 hu).2

/-- The exponents of the incidence numbers of the join and of the product differ by the number of
the factors before `v`. -/
theorem joinExponent_coe (η : V → NonemptyFinset W) (v : V) (w : W) :
    joinExponent (fun u => (η u).1) v w = ProductComplex.facetExponent η v w + #{u | u < v} := by
  have h : ∑ u with u < v, #(η u).1 = ∑ u with u < v, (#(η u).1 - 1) + #{u | u < v} := by
    rw [card_eq_sum_ones {u | u < v}, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => (Nat.sub_add_cancel (η u).2.card_pos).symm
  rw [joinExponent, ProductComplex.facetExponent, add_assoc, h]

/-- **The comparison of the incidence numbers** of the simplex `∗ η x` and of the product `∏ η x` at
the facet without the element `w` of `η v`. -/
theorem neg_one_pow_evenCard_mul (η : V → NonemptyFinset W) {v : V} {w : W} (hw : w ∈ (η v).1) :
    (-1 : ℤ) ^ evenCard (fun u => (η u).1) * joinSign (fun u => (η u).1) v w =
      ProductComplex.facetSign η v w * (-1) ^ evenCard (eraseAt (fun u => (η u).1) v w) := by
  rw [joinSign, joinExponent_coe, ProductComplex.facetSign, ← pow_add, ← pow_add,
    ← evenCard_eraseAt (η := fun u => (η u).1) hw]
  split_ifs with h
  · rw [neg_one_pow_congr]
    rw [Nat.even_add_one] at h
    simp only [Nat.even_add, h, Nat.even_add_one]
    tauto
  · rw [neg_one_pow_congr]
    rw [Nat.even_add_one, not_not] at h
    simp only [Nat.even_add, h]
    tauto

end Signs

variable {V W : Type u} [Fintype V] [LinearOrder V] [LinearOrder W] {R : Type u} [CommRing R]
  {L : JoinComplex V W} {M : ModuleCat.{u} R} {k n i : ℕ}

/-! ### The shift of the degrees -/

/-- The embedding of the degrees that gives the shift by `k`: the restriction of a cochain complex
`C` along it has the module `C^{i + k}` in degree `i`, and the differentials of `C`. -/
def shiftEmbedding (k : ℕ) : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℕ) :=
  ComplexShape.Embedding.mk' _ _ (· + k) (fun _ _ h => Nat.add_right_cancel h) fun i j => by
    change i + 1 = j ↔ i + k + 1 = j + k
    omega

instance (k : ℕ) : (shiftEmbedding k).IsRelIff where
  rel' i j h := by
    change i + k + 1 = j + k at h
    change i + 1 = j
    omega

@[simp] theorem shiftEmbedding_f (k i : ℕ) : (shiftEmbedding k).f i = i + k := rfl

/-! ### The cochains with full support -/

section Full

variable (R L M) in
/-- The complex of the cochains with full support: the cochains of `L` that vanish on the cells
whose support is not `V`. -/
abbrev fullCochains : CochainComplex (ModuleCat.{u} R) ℕ :=
  relCochainComplex R L M (properSupport V W)

omit [LinearOrder V] [LinearOrder W] in
/-- There are no cochains with full support in the degrees below `|V| - 1`. -/
theorem eq_zero_of_mem_relCochains_properSupport {f : L.Cell n → M}
    (hf : f ∈ relCochains R L M (properSupport V W) n) (hn : n + 1 < Fintype.card V) : f = 0 := by
  funext η
  refine hf η fun h => ?_
  have h₁ := card_supp_le_size η.1
  rw [h, card_univ, η.2.2] at h₁
  omega

end Full

/-! ### The map `ρ` -/

section Rho

variable (hk : Fintype.card V = k + 1)

variable (L i) in
/-- A cell of dimension `i` of the complex of products, as a cell of `L` of dimension
`i + |V| - 1`. -/
def fullCell (η : L.fullCells.Cell i) : L.Cell (i + k) :=
  ⟨fun v => (η.1 v).1, η.2.1, by rw [size_coe, η.2.2, hk, add_assoc]⟩

omit [LinearOrder V] [LinearOrder W] in
@[simp] theorem fullCell_coe (η : L.fullCells.Cell i) :
    (fullCell L i hk η).1 = fun v => (η.1 v).1 := rfl

omit [LinearOrder V] [LinearOrder W] in
theorem fullCell_injective : Function.Injective (fullCell L i hk) := fun _ _ h =>
  Subtype.ext (funext fun v => Subtype.ext (congrFun (congrArg Subtype.val h) v))

omit [LinearOrder V] [LinearOrder W] in
/-- The cells with full support are the cells of the complex of products. -/
theorem exists_fullCell_eq (η : L.Cell (i + k)) (h : η.1 ∉ properSupport V W) :
    ∃ θ, fullCell L i hk θ = η := by
  rw [not_mem_properSupport_iff] at h
  refine ⟨⟨fun v => ⟨η.1 v, h v⟩, η.2.1, ?_⟩, rfl⟩
  have h₁ := size_coe fun v => (⟨η.1 v, h v⟩ : NonemptyFinset W)
  have h₂ : size (fun v => η.1 v) = i + k + 1 := η.2.2
  dsimp only at h₁
  omega

variable (R L M i) in
/-- **The map `ρ`**: a cochain `f` of the complex of joins `L` goes to the cochain
`η ↦ (-1)^{c(η)} f(η)` of the complex of products of the cells with full support. -/
def rho : (L.Cell (i + k) → M) →ₗ[R] (L.fullCells.Cell i → M) where
  toFun f η := (-1 : ℤ) ^ evenCard (fun v => (η.1 v).1) • f (fullCell L i hk η)
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' _ _ := funext fun _ => smul_comm _ _ _

omit [LinearOrder W] in
theorem rho_apply (f : L.Cell (i + k) → M) (η : L.fullCells.Cell i) :
    rho R L M i hk f η =
      (-1 : ℤ) ^ evenCard (fun v => (η.1 v).1) • f (fullCell L i hk η) := rfl

omit [LinearOrder V] [LinearOrder W] in
theorem neg_one_pow_smul_smul {M : Type*} [AddCommGroup M] (a : ℕ) (m : M) :
    (-1 : ℤ) ^ a • (-1 : ℤ) ^ a • m = m := by
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

omit [LinearOrder W] in
/-- On the dual basis: `ρ` maps the cochain with the value `m` on the simplex `∗ η x` and `0`
elsewhere to the cochain with the value `(-1)^{c(η)} m` on the product `∏ η x` and `0` elsewhere. -/
theorem rho_single [DecidableEq (L.Cell (i + k))] [DecidableEq (L.fullCells.Cell i)]
    (η : L.fullCells.Cell i) (m : M) :
    rho R L M i hk (Pi.single (fullCell L i hk η) m) =
      Pi.single η ((-1 : ℤ) ^ evenCard (fun v => (η.1 v).1) • m) := by
  funext θ
  rw [rho_apply]
  rcases eq_or_ne θ η with rfl | h
  · rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne ((fullCell_injective hk).ne h), smul_zero]

omit [LinearOrder W] in
/-- The value of `ρ f`, also on functions that are not cells. -/
theorem cochainValue_rho (f : L.Cell (i + k) → M) (θ : V → NonemptyFinset W) :
    ProductComplex.cochainValue (rho R L M i hk f) θ =
      (-1 : ℤ) ^ evenCard (fun v => (θ v).1) • valueAt f fun v => (θ v).1 := by
  by_cases h : θ ∈ L.fullCells ∧ ProductComplex.dim θ = i
  · have hs : size (fun v => (θ v).1) = i + k + 1 := by rw [size_coe, h.2, hk, add_assoc]
    rw [ProductComplex.cochainValue_of_mem _ h.1 h.2, valueAt_of_mem _ h.1 hs]
    rfl
  · rw [ProductComplex.cochainValue, dite_eq_right h, valueAt_of_not, smul_zero]
    refine fun h' => h ⟨h'.1, ?_⟩
    have h₁ := size_coe θ
    omega

/-- **`ρ` commutes with the coboundaries** on the cochains with full support. -/
theorem rho_coboundary {f : L.Cell (i + k) → M}
    (hf : f ∈ relCochains R L M (properSupport V W) (i + k)) (η : L.fullCells.Cell (i + 1))
    (η' : L.Cell (i + k + 1)) (h : η'.1 = fun v => (η.1 v).1) :
    (-1 : ℤ) ^ evenCard (fun v => (η.1 v).1) • coboundary R L M (i + k) f η' =
      ProductComplex.cellCoboundary R L.fullCells M i (rho R L M i hk f) η := by
  rw [coboundary_apply, ProductComplex.cellCoboundary_apply, h, smul_sum]
  simp only [smul_sum]
  rw [← sum_sigma univ (fun v => (η.1 v).1) fun p : Σ _ : V, W =>
    (-1 : ℤ) ^ evenCard (fun v => (η.1 v).1) • joinSign (fun v => (η.1 v).1) p.1 p.2 •
      valueAt f (eraseAt (fun v => (η.1 v).1) p.1 p.2)]
  refine (sum_subset (fun p hp => ?_) fun p hp hp' => ?_).symm.trans (sum_congr rfl fun p hp => ?_)
  · exact mem_sigma.2 ⟨mem_univ _, (ProductComplex.mem_facetIndex.1 hp).1⟩
  · have hw := (mem_sigma.1 hp).2
    have hc : #(η.1 p.1).1 ≤ 1 := by
      by_contra hc
      exact hp' (ProductComplex.mem_facetIndex.2 ⟨hw, not_le.1 hc⟩)
    rw [valueAt_of_mem_relCochains hf, smul_zero, smul_zero]
    rw [mem_properSupport, Ne, supp_eq_univ_iff]
    intro h'
    have := (h' p.1).card_pos
    rw [eraseAt_self, card_erase_of_mem hw] at this
    omega
  · obtain ⟨hw, hc⟩ := ProductComplex.mem_facetIndex.1 hp
    have he : eraseAt (fun v => (η.1 v).1) p.1 p.2 =
        fun v => (ProductComplex.del η.1 p.1 p.2 v).1 := by
      funext u
      rw [ProductComplex.coe_del hc]
      split_ifs with hu
      · subst hu
        exact eraseAt_self _ _ _
      · exact eraseAt_of_ne hu _
    rw [cochainValue_rho, smul_smul, neg_one_pow_evenCard_mul _ hw, he, ← smul_smul]

omit [LinearOrder W] in
/-- Every cochain of the complex of products is the image of exactly one cochain with full
support. -/
theorem bijective_rho : Function.Bijective
    fun f : relCochains R L M (properSupport V W) (i + k) => rho R L M i hk f.1 := by
  classical
  constructor
  · intro f g h
    refine Subtype.ext (funext fun η => ?_)
    by_cases hη : η.1 ∈ properSupport V W
    · rw [f.2 η hη, g.2 η hη]
    · obtain ⟨θ, rfl⟩ := exists_fullCell_eq hk η hη
      have := congrFun h θ
      dsimp only at this
      rw [rho_apply, rho_apply] at this
      rw [← neg_one_pow_smul_smul (evenCard fun v => (θ.1 v).1) (f.1 _), this,
        neg_one_pow_smul_smul]
  · intro g
    refine ⟨⟨fun η => if h : ∃ θ, fullCell L i hk θ = η then
      (-1 : ℤ) ^ evenCard η.1 • g h.choose else 0, fun η hη => dite_eq_right ?_⟩, ?_⟩
    · rintro ⟨θ, rfl⟩
      exact coe_notMem_properSupport θ.1 hη
    · funext θ
      have h : ∃ θ', fullCell L i hk θ' = fullCell L i hk θ := ⟨θ, rfl⟩
      dsimp only
      rw [rho_apply, dite_eq_left h, fullCell_injective hk h.choose_spec, fullCell_coe,
        neg_one_pow_smul_smul]

variable (R L M i) in
/-- The map `ρ` on the cochains with full support, as a linear equivalence. -/
def rhoEquiv : relCochains R L M (properSupport V W) (i + k) ≃ₗ[R] (L.fullCells.Cell i → M) :=
  LinearEquiv.ofBijective
    ((rho R L M i hk).comp (relCochains R L M (properSupport V W) (i + k)).subtype)
    (bijective_rho hk)

omit [LinearOrder W] in
@[simp] theorem rhoEquiv_apply (f : relCochains R L M (properSupport V W) (i + k)) :
    rhoEquiv R L M i hk f = rho R L M i hk f.1 := rfl

theorem d_rhoEquiv (f : relCochains R L M (properSupport V W) (i + k))
    (f' : relCochains R L M (properSupport V W) (i + 1 + k))
    (h : (fullCochains R L M).d (i + k) (i + 1 + k) f = f') :
    ProductComplex.cellCoboundary R L.fullCells M i (rhoEquiv R L M i hk f) =
      rhoEquiv R L M (i + 1) hk f' := by
  funext η
  have key : ∀ (m : ℕ) (hm : i + k + 1 = m) (g : relCochains R L M (properSupport V W) m)
      (_ : (fullCochains R L M).d (i + k) m f = g) (η' : L.Cell m)
      (_ : η'.1 = fun v => (η.1 v).1),
      (-1 : ℤ) ^ evenCard (fun v => (η.1 v).1) • g.1 η' =
        ProductComplex.cellCoboundary R L.fullCells M i (rho R L M i hk f.1) η := by
    rintro m rfl g rfl η' hη'
    rw [← rho_coboundary hk f.2 η η' hη']
    exact congrArg (fun g : L.Cell (i + k + 1) → M => _ • g η') (relCochainComplex_d_apply f)
  exact (key (i + 1 + k) (by omega) f' h (fullCell L (i + 1) hk η) rfl).symm

variable (R L M) in
/-- **The isomorphism `ρ*` of cochain complexes** between the complex of the cochains of `L` with
full support, shifted by `|V| - 1`, and the cellular cochain complex of the complex of products. The
shift does not change the signs of the differentials. -/
def rhoIso : (fullCochains R L M).restriction (shiftEmbedding k) ≅
    ProductComplex.cellCochainComplex R L.fullCells M :=
  HomologicalComplex.Hom.isoOfComponents (fun i => (rhoEquiv R L M i hk).toModuleIso) (by
    rintro i _ rfl
    ext1
    refine LinearMap.ext fun f => ?_
    exact (ProductComplex.cellCochainComplex_d_apply _).trans (d_rhoEquiv hk f _ rfl))

theorem rhoIso_hom_f_apply (f : relCochains R L M (properSupport V W) (i + k))
    (η : L.fullCells.Cell i) :
    ((rhoIso R L M hk).hom.f i f : L.fullCells.Cell i → M) η =
      (-1 : ℤ) ^ evenCard (fun v => (η.1 v).1) • f.1 (fullCell L i hk η) := rfl

/-! ### Cohomology -/

omit [LinearOrder V] [LinearOrder W] in
theorem mem_relCochains_eq_zero {f : relCochains R L M (properSupport V W) n}
    (hn : n + 1 < Fintype.card V) : f = 0 :=
  Subtype.ext (eq_zero_of_mem_relCochains_properSupport f.2 hn)

variable (R L M i k) in
/-- The class map on the cocycles with full support. -/
def fullCocycleClass : LinearMap.ker ((fullCochains R L M).d (i + k) (i + k + 1)).hom →ₗ[R]
    (fullCochains R L M).homology (i + k) :=
  (fullCochains R L M).moduleCatHomologyClass (CochainComplex.next _ _) (Submodule.subtype _)
    fun f => f.2

include hk in
theorem cellCoboundary_rhoEquiv_eq_zero (f : relCochains R L M (properSupport V W) (i + k))
    (hf : (fullCochains R L M).d (i + k) (i + k + 1) f = 0) :
    (ProductComplex.cellCochainComplex R L.fullCells M).d i (i + 1)
      (rhoEquiv R L M i hk f) = 0 := by
  refine (ProductComplex.cellCochainComplex_d_apply _).trans ?_
  have h : (fullCochains R L M).d (i + k) (i + 1 + k) f = 0 := by
    have key : ∀ m, i + k + 1 = m → (fullCochains R L M).d (i + k) m f = 0 := by
      rintro _ rfl
      exact hf
    exact key _ (by omega)
  exact (d_rhoEquiv hk f 0 h).trans (map_zero _)

theorem exists_d_eq_iff (f : relCochains R L M (properSupport V W) (i + k)) :
    (∃ g, (fullCochains R L M).d ((ComplexShape.up ℕ).prev (i + k)) (i + k) g = f) ↔
      ∃ g, (ProductComplex.cellCochainComplex R L.fullCells M).d
        ((ComplexShape.up ℕ).prev i) i g = rhoEquiv R L M i hk f := by
  rcases i with _ | i
  · have h₁ : ∀ g, (ProductComplex.cellCochainComplex R L.fullCells M).d
        ((ComplexShape.up ℕ).prev 0) 0 g = 0 := fun g => by
      rw [(ProductComplex.cellCochainComplex R L.fullCells M).shape _ _ (by simp)]
      rfl
    have h₂ : ∀ g, (fullCochains R L M).d ((ComplexShape.up ℕ).prev (0 + k)) (0 + k) g = 0 := by
      intro g
      rcases k with _ | k
      · rw [(fullCochains R L M).shape _ _ (by simp)]
        rfl
      · have h : (ComplexShape.up ℕ).prev (0 + (k + 1)) = 0 + k := CochainComplex.prev_nat_succ _
        have hg : g = 0 := by
          revert g
          rw [h]
          exact fun g => mem_relCochains_eq_zero (by omega)
        rw [hg, map_zero]
    simp only [h₁, h₂, exists_const]
    exact ⟨fun h => (map_zero (rhoEquiv R L M 0 hk)).symm.trans (congrArg _ h),
      fun h => (rhoEquiv R L M 0 hk).injective ((map_zero (rhoEquiv R L M 0 hk)).trans h)⟩
  · have h₁ : (ComplexShape.up ℕ).prev (i + 1) = i := CochainComplex.prev_nat_succ _
    have h₂ : (ComplexShape.up ℕ).prev (i + 1 + k) = i + k := by
      rw [add_right_comm]
      exact CochainComplex.prev_nat_succ _
    rw [h₁, h₂]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨rhoEquiv R L M i hk g,
        (ProductComplex.cellCochainComplex_d_apply _).trans (d_rhoEquiv hk g f hg)⟩
    · rintro ⟨g, hg⟩
      obtain ⟨g, rfl⟩ := (rhoEquiv R L M i hk).surjective g
      refine ⟨g, (rhoEquiv R L M (i + 1) hk).injective ?_⟩
      exact (d_rhoEquiv hk g _ rfl).symm.trans
        ((ProductComplex.cellCochainComplex_d_apply _).symm.trans hg)

variable (R L M i) in
/-- The map that sends a cocycle `f` with full support to the class of `ρ f`. -/
def rhoCocycleClass : LinearMap.ker ((fullCochains R L M).d (i + k) (i + k + 1)).hom →ₗ[R]
    (ProductComplex.cellCochainComplex R L.fullCells M).homology i :=
  (ProductComplex.cellCochainComplex R L.fullCells M).moduleCatHomologyClass
    (CochainComplex.next _ _) ((rhoEquiv R L M i hk).toLinearMap ∘ₗ Submodule.subtype _)
    fun f => cellCoboundary_rhoEquiv_eq_zero hk f.1 f.2

variable (R L M i) in
theorem exists_fullHomologyEquiv :
    ∃ e : (fullCochains R L M).homology (i + k) ≃ₗ[R]
        (ProductComplex.cellCochainComplex R L.fullCells M).homology i,
      ∀ f, e (fullCocycleClass R L M k i f) = rhoCocycleClass R L M i hk f := by
  refine exists_linearEquiv_of_ker_eq _ _ ?_ ?_ fun f => ?_
  · exact HomologicalComplex.moduleCatHomologyClass_surjective _ _ _ _ fun f hf => ⟨⟨f, hf⟩, rfl⟩
  · refine HomologicalComplex.moduleCatHomologyClass_surjective _ _ _ _ fun g hg => ?_
    obtain ⟨f, rfl⟩ := (rhoEquiv R L M i hk).surjective g
    refine ⟨⟨f, ?_⟩, rfl⟩
    have key : ∀ m, i + 1 + k = m → (fullCochains R L M).d (i + k) m f = 0 := by
      rintro _ rfl
      refine (rhoEquiv R L M (i + 1) hk).injective
        (Eq.trans ?_ (map_zero (rhoEquiv R L M (i + 1) hk)).symm)
      exact (d_rhoEquiv hk f _ rfl).symm.trans
        ((ProductComplex.cellCochainComplex_d_apply _).symm.trans hg)
    exact key _ (by omega)
  · have h₁ := HomologicalComplex.moduleCatHomologyClass_eq_zero_iff _
      (CochainComplex.next ℕ (i + k)) (Submodule.subtype _) (fun f => f.2) rfl f
    have h₂ := HomologicalComplex.moduleCatHomologyClass_eq_zero_iff
      (ProductComplex.cellCochainComplex R L.fullCells M) (CochainComplex.next ℕ i)
      ((rhoEquiv R L M i hk).toLinearMap ∘ₗ Submodule.subtype _)
      (fun f => cellCoboundary_rhoEquiv_eq_zero hk f.1 f.2) rfl f
    exact h₁.trans ((exists_d_eq_iff hk f.1).trans h₂.symm)

variable (R L M i) in
/-- **The cohomology of the cochains with full support** in degree `i + |V| - 1` is the cohomology
of the complex of products in degree `i`. -/
def fullHomologyEquiv : (fullCochains R L M).homology (i + k) ≃ₗ[R]
    (ProductComplex.cellCochainComplex R L.fullCells M).homology i :=
  (exists_fullHomologyEquiv R L M i hk).choose

/-- The isomorphism maps the class of a cocycle `f` to the class of `ρ f`. -/
theorem fullHomologyEquiv_fullCocycleClass
    (f : LinearMap.ker ((fullCochains R L M).d (i + k) (i + k + 1)).hom) :
    fullHomologyEquiv R L M i hk (fullCocycleClass R L M k i f) = rhoCocycleClass R L M i hk f :=
  (exists_fullHomologyEquiv R L M i hk).choose_spec f

end Rho

end TopComb.JoinComplex
