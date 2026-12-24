module

public import TopComb.SerreGeneralGroups.CupProducts
public import TopComb.SerreGeneralGroups.SingularCharts

/-!
# Cohomology of a disjoint union of singular complexes

Let `f j : K j → L` be a family of maps of simplicial sets such that every simplex of `L` is the
image of exactly one simplex of exactly one `K j` (`TopComb.IsSimplexDecomposition`). The cochains
of `L` are then the families of cochains of the `K j`. For a space the inclusions of the unions of
path components form such a family; no topology on the set of components is used.

* `TopComb.IsSimplexDecomposition.exists_pairClass`, `.pairClass_eq_zero`: for pairs of simplicial
  sets, a class of the cohomology of the whole pair is the same as a family of classes of the parts;
* `TopComb.IsSimplexDecomposition.exists_class`, `.class_eq_zero`: the same for spaces;
* `TopComb.bijective_pairLerayHirsch_of_decomposition`: the Leray–Hirsch map of a pair over a space
  is bijective if it is bijective over all parts.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial SSet TauCeti HomologicalComplex

namespace TopComb

variable {k : Type} [CommRing k] {J : Type}

local notation "kk" => ModuleCat.of k k

/-- Every simplex of `L` is the image of exactly one simplex of exactly one of the simplicial sets
`K j`. -/
def IsSimplexDecomposition {K : J → SSet.{0}} {L : SSet.{0}} (f : ∀ j, K j ⟶ L) : Prop :=
  ∀ n : ℕ, Function.Bijective fun s : Σ j, K j _⦋n⦌ ↦ (f s.1).app (op ⦋n⦌) s.2

namespace IsSimplexDecomposition

variable {K : J → SSet.{0}} {L : SSet.{0}} {f : ∀ j, K j ⟶ L} (hf : IsSimplexDecomposition f)
include hf

omit [CommRing k] in
/-- A family of functions on the simplices of the parts comes from a function on the simplices of
the whole. -/
theorem exists_glue {n : ℕ} (φ : ∀ j, K j _⦋n⦌ → k) :
    ∃ ψ : L _⦋n⦌ → k, ∀ j, ψ ∘ (f j).app (op ⦋n⦌) = φ j := by
  let e := Equiv.ofBijective _ (hf n)
  exact ⟨fun y ↦ φ (e.symm y).1 (e.symm y).2, fun j ↦ funext fun x ↦
    congrArg (fun s : Σ j, K j _⦋n⦌ ↦ φ s.1 s.2) (e.symm_apply_apply ⟨j, x⟩)⟩

omit [CommRing k] in
/-- Functions on the simplices of the whole are equal if they agree on all parts. -/
theorem eq_of_comp_eq {n : ℕ} {ψ ψ' : L _⦋n⦌ → k}
    (h : ∀ j, ψ ∘ (f j).app (op ⦋n⦌) = ψ' ∘ (f j).app (op ⦋n⦌)) : ψ = ψ' := by
  funext y
  obtain ⟨⟨j, x⟩, rfl⟩ := (hf n).2 y
  exact congrFun (h j) x

variable {T : L.Subcomplex} {T' : ∀ j, (K j).Subcomplex}
  (hT : ∀ j, T.preimage (f j) ≤ T' j)
include hT

/-- A function on the simplices of the whole vanishes on a subcomplex if it does so on all
parts. -/
theorem vanishesOn {n : ℕ} {ψ : L _⦋n⦌ → k}
    (h : ∀ j, VanishesOn (T' j) (ψ ∘ (f j).app (op ⦋n⦌))) : VanishesOn T ψ := fun y hy ↦ by
  obtain ⟨⟨j, x⟩, rfl⟩ := (hf n).2 y
  exact h j x (hT j _ hy)

/-- A function on the simplices of the whole is a relative coboundary if it is one on all parts. -/
theorem isRelCobd {n : ℕ} {ψ : L _⦋n⦌ → k}
    (h : ∀ j, IsRelCobd (T' j) (ψ ∘ (f j).app (op ⦋n⦌))) : IsRelCobd T ψ := by
  cases n with
  | zero => exact hf.eq_of_comp_eq fun j ↦ h j
  | succ n =>
    choose w hw hdw using h
    obtain ⟨W, hW⟩ := hf.exists_glue w
    refine ⟨W, hf.vanishesOn hT fun j ↦ (hW j).symm ▸ hw j, hf.eq_of_comp_eq fun j ↦ ?_⟩
    rw [← simplexCobd_comp, hW, hdw]

omit hT in
/-- A function on the simplices of the whole is a cocycle if it is one on all parts. -/
theorem simplexCobd_eq_zero {n : ℕ} {ψ : L _⦋n⦌ → k}
    (h : ∀ j, simplexCobd (K j) n (ψ ∘ (f j).app (op ⦋n⦌)) = 0) : simplexCobd L n ψ = 0 :=
  hf.eq_of_comp_eq fun j ↦ by
    rw [← simplexCobd_comp, h]
    rfl

end IsSimplexDecomposition

section Pairs

variable {P : SSetPair.{0}} {Q : J → SSetPair.{0}} {f : ∀ j, Q j ⟶ P}
  (hf : IsSimplexDecomposition fun j ↦ (f j).right)
  (hT : ∀ j, (pairSub P).preimage (f j).right ≤ pairSub (Q j))
include hf hT

/-- A class of a pair is zero if its restrictions to all parts are zero. -/
theorem IsSimplexDecomposition.pairClass_eq_zero {n : ℕ} {w : (relCochains k P).homology n}
    (h : ∀ j, relPullback k (f j) n w = 0) : w = 0 := by
  obtain ⟨z, rfl⟩ := surjective_relClass w
  refine (relClass_eq_zero_iff z).2 (hf.isRelCobd hT fun j ↦ ?_)
  exact (relClass_eq_zero_iff _).1 ((homologyMap_relClass (f j) z).symm.trans (h j))

/-- Every family of classes of the parts is the family of the restrictions of a class. -/
theorem IsSimplexDecomposition.exists_pairClass {n : ℕ}
    (w : ∀ j, (relCochains k (Q j)).homology n) :
    ∃ v : (relCochains k P).homology n, ∀ j, relPullback k (f j) n v = w j := by
  choose z hz using fun j ↦ surjective_relClass (w j)
  obtain ⟨ψ, hψ⟩ := hf.exists_glue fun j ↦ (z j).1
  have h : ψ ∈ relCocycles k P n :=
    ⟨hf.vanishesOn hT fun j ↦ (hψ j).symm ▸ (z j).2.1,
      hf.simplexCobd_eq_zero fun j ↦ (hψ j).symm ▸ (z j).2.2⟩
  refine ⟨relClass k P n ⟨ψ, h⟩, fun j ↦ (homologyMap_relClass (f j) ⟨ψ, h⟩).trans ?_⟩
  rw [← hz]
  exact congrArg _ (Subtype.ext (hψ j))

end Pairs

section Spaces

variable {Y Y' : TopCat.{0}}

/-- The restriction of a class given by a function on simplices. -/
theorem IsClassOfValues.map {p : ℕ} {u : Y.singularCohomology kk k kk p}
    {a : (TopCat.toSSet.obj Y) _⦋p⦌ → k} (h : IsClassOfValues u a) (g : Y' ⟶ Y) :
    IsClassOfValues (TopCat.singularCohomologyMap g p u)
      (a ∘ (TopCat.toSSet.map g).app (op ⦋p⦌)) := by
  obtain ⟨x, hx, rfl, rfl⟩ := h
  let F := TopCat.singularCochainComplexMap (R := kk) (k := k) (M := kk) g
  refine ⟨F.f p x, d_f_eq_zero F hx, ?_, (homologyMap_kerClass F x hx).symm⟩
  exact funext fun σ ↦ cochainValuesEquiv_chainComplexMap k kk (TopCat.toSSet.obj Y')
    (TopCat.toSSet.map g) p x σ

/-- A class is determined by a cocycle. -/
theorem IsClassOfValues.eq {p : ℕ} {u u' : Y.singularCohomology kk k kk p}
    {a : (TopCat.toSSet.obj Y) _⦋p⦌ → k} (h : IsClassOfValues u a) (h' : IsClassOfValues u' a) :
    u = u' :=
  sub_eq_zero.1 ((h.sub h').eq_zero (by rw [sub_self]; exact isRelCobd_zero _))

variable {Z : J → TopCat.{0}} {f : ∀ j, Z j ⟶ Y}
  (hf : IsSimplexDecomposition fun j ↦ TopCat.toSSet.map (f j))
include hf

/-- A class of a space is zero if its restrictions to all parts are zero. -/
theorem IsSimplexDecomposition.class_eq_zero {n : ℕ} {u : Y.singularCohomology kk k kk n}
    (h : ∀ j, TopCat.singularCohomologyMap (f j) n u = 0) : u = 0 := by
  obtain ⟨a, -, -, ha⟩ := exists_values_of_class u
  exact ha.eq_zero (hf.isRelCobd (T := ⊥) (T' := fun _ ↦ ⊥) (fun j _ _ h ↦ h) fun j ↦
    (ha.map (f j)).isRelCobd (h j))

/-- Every family of classes of the parts is the family of the restrictions of a class. -/
theorem IsSimplexDecomposition.exists_class {n : ℕ} (u : ∀ j, (Z j).singularCohomology kk k kk n) :
    ∃ v : Y.singularCohomology kk k kk n, ∀ j, TopCat.singularCohomologyMap (f j) n v = u j := by
  choose a _ ha ha' using fun j ↦ exists_values_of_class (u j)
  obtain ⟨ψ, hψ⟩ := hf.exists_glue a
  obtain ⟨v, hv⟩ := exists_isClassOfValues
    (hf.simplexCobd_eq_zero fun j ↦ (hψ j).symm ▸ ha j)
  exact ⟨v, fun j ↦ (hv.map (f j)).eq ((hψ j).symm ▸ ha' j)⟩

end Spaces

/-- **The Leray–Hirsch map over the parts of a decomposition.** Let the pairs `Q j` over `Z j` be
the parts of a pair `P` over `Y`: every singular simplex of `Y` and of the ambient space of `P` lies
in exactly one part. If the Leray–Hirsch maps of the restricted classes are bijective over all
parts, the Leray–Hirsch map of `P` is bijective. -/
theorem bijective_pairLerayHirsch_of_decomposition {ι : ℕ → Type} [∀ q, Fintype (ι q)]
    {P : TopPair.{0}} {Q : J → TopPair.{0}} {Y : TopCat.{0}} {Z : J → TopCat.{0}} (g : P.fst ⟶ Y)
    (g' : ∀ j, (Q j).fst ⟶ Z j) (φ : ∀ j, Q j ⟶ P) (f : ∀ j, Z j ⟶ Y)
    (hg : ∀ j, TopPair.Hom.fst (φ j) ≫ g = g' j ≫ f j)
    (hf : IsSimplexDecomposition fun j ↦ TopCat.toSSet.map (f j))
    (hφ : IsSimplexDecomposition fun j ↦ TopCat.toSSet.map (TopPair.Hom.fst (φ j)))
    (hT : ∀ j x, TopPair.Hom.fst (φ j) x ∈ Set.range P.map → x ∈ Set.range (Q j).map)
    (c : ∀ p, ι p → P.singularCohomology kk k kk p) (m : ℕ)
    (h : ∀ j, Function.Bijective (pairLerayHirsch kk (Q j) (g' j)
      (fun p i ↦ TopPair.singularCohomologyMap (φ j) p (c p i)) m)) :
    Function.Bijective (pairLerayHirsch kk P g c m) := by
  have hT' : ∀ j, (pairSub (TopPair.toSSetPair.obj P)).preimage
      (TopPair.toSSetPair.map (φ j)).right ≤ pairSub (TopPair.toSSetPair.obj (Q j)) := by
    intro j n x hx
    obtain ⟨n⟩ := n
    exact mem_pairSub_toSSetPair.2 fun t ↦ hT j _ (mem_pairSub_toSSetPair.1 hx t)
  have key (j : J) (u : LHSource kk (ι := ι) Y m) :
      pairLerayHirsch kk (Q j) (g' j) (fun p i ↦ TopPair.singularCohomologyMap (φ j) p (c p i)) m
        (lhSourceMap kk (f j) m u) = TopPair.singularCohomologyMap (φ j) m
          (pairLerayHirsch kk P g c m u) :=
    pairLerayHirsch_naturality (φ j) (g' j) g (f j) (hg j) c m u
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun u hu ↦ funext fun i ↦ ?_
    refine hf.class_eq_zero fun j ↦ ?_
    have h₁ : lhSourceMap kk (f j) m u = 0 := (h j).1 (by rw [key, hu, map_zero, map_zero])
    exact congrFun h₁ i
  · intro w
    choose u hu using fun j ↦ (h j).2 (TopPair.singularCohomologyMap (φ j) m w)
    choose v hv using fun i : LHIndex ι m ↦ hf.exists_class fun j ↦ u j i
    refine ⟨v, sub_eq_zero.1 (IsSimplexDecomposition.pairClass_eq_zero
      (P := TopPair.toSSetPair.obj P) (f := fun j ↦ TopPair.toSSetPair.map (φ j)) hφ hT'
        fun j ↦ ?_)⟩
    refine (map_sub (relPullback k (TopPair.toSSetPair.map (φ j)) m) _ _).trans (sub_eq_zero.2 ?_)
    refine (key j v).symm.trans (Eq.trans ?_ (hu j))
    exact congrArg _ (funext fun i ↦ hv i j)

end TopComb
