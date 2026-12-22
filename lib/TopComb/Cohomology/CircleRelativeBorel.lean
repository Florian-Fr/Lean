module

public import TopComb.Cohomology.CircleRelativePrincipal
public import TopComb.TransformationGroups.UniversalTwistedBorel

/-!
# The circle Borel construction of a pair

For every invariant subspace the induced inclusion of Milnor Borel
constructions is a topological embedding. Its inverse image in the
principal circle bundle is the product of the join with the subspace.
This proves the parity estimate with a finiteness hypothesis only on
ordinary relative cohomology.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology TauCeti Module Set MulAction

namespace TopComb.CircleRelative

open CircleBorel

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] (A : SubMulAction Circle X)

/-- The ordinary pair underlying a circle action. -/
abbrev underlying : TopPair := TopPair.ofSubset (X := TopCat.of X) (A : Set X)

/-- Inclusion of the principal spaces. -/
def totalIncl : C(MilnorJoin Circle × A, MilnorJoin Circle × X) :=
  ⟨Prod.map id Subtype.val, continuous_id.prodMap continuous_subtype_val⟩

theorem total_embedding : IsEmbedding (totalIncl A) := IsEmbedding.id.prodMap IsEmbedding.subtypeVal

/-- The induced map between Borel spaces. -/
def incl : C(Base A, Base X) :=
  MilnorJoin.borelMap (G := Circle) (ContinuousMap.subtypeVal (A : Set X))
    (fun _ _ => rfl)

theorem incl_mk (e : MilnorJoin Circle) (a : A) :
    incl A (BalancedProduct.mk Circle e a) = BalancedProduct.mk Circle e (a : X) := rfl

theorem mem_total_iff (z : MilnorJoin Circle × X) :
    z ∈ Set.range (totalIncl A) ↔ Quotient.mk (orbitRel Circle _) z ∈ Set.range (incl A) := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨BalancedProduct.mk Circle y.1 y.2, rfl⟩
  · rintro ⟨⟨e,a⟩,he⟩
    obtain ⟨g,hg⟩ := orbitRel_apply.mp (Quotient.exact he.symm)
    exact ⟨g • (e,a),hg⟩

variable [ContinuousSMul Circle X]

/-- Passage to orbit spaces preserves this equivariant embedding. -/
theorem incl_embedding : IsEmbedding (incl A) := by
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.mp (incl A).continuous) ?_⟩, ?_⟩
  · intro U hU
    let q := Quotient.mk (orbitRel Circle (MilnorJoin Circle × X))
    let q' := Quotient.mk (orbitRel Circle (MilnorJoin Circle × A))
    have hq : IsOpenQuotientMap q := isOpenQuotientMap_quotientMk
    have hq' : IsOpenQuotientMap q' := isOpenQuotientMap_quotientMk
    obtain ⟨O,hO,hOU⟩ := (total_embedding A).isOpen_iff.mp (hU.preimage hq'.continuous)
    refine isOpen_induced_iff.mpr ⟨q '' O,hq.isOpenMap O hO,?_⟩
    ext z
    induction z using Quotient.inductionOn with
    | h y =>
      change q (totalIncl A y) ∈ q '' O ↔ q' y ∈ U
      constructor
      · rintro ⟨x,hx,he⟩
        obtain ⟨g,hg⟩ := orbitRel_apply.mp (Quotient.exact he)
        have hm : g • y ∈ q' ⁻¹' U := by
          rw [← hOU]
          change g • (totalIncl A y) ∈ O
          rw [show g • (totalIncl A y) = x from hg]; exact hx
        have he' : q' (g • y) = q' y := Quotient.sound (mem_orbit y g)
        exact he' ▸ (show q' (g • y) ∈ U from hm)
      · intro hy
        refine ⟨totalIncl A y,?_,rfl⟩
        change y ∈ totalIncl A ⁻¹' O
        rwa [hOU]
  · rintro ⟨e,a⟩ ⟨e',a'⟩ he
    obtain ⟨g,hg,ha⟩ := BalancedProduct.mk_eq_mk_iff.mp
      (show BalancedProduct.mk Circle e a.val = BalancedProduct.mk Circle e' a'.val from he)
    exact BalancedProduct.mk_eq_mk_iff.mpr ⟨g,hg,Subtype.ext ha⟩

/-- The pair of circle Borel spaces, formed with Milnor's countable join. -/
def borel : TopPair := TopPair.of (TopCat.ofHom (incl A)) (incl_embedding A)

/-- Singular cohomology of a topological pair with field coefficients. -/
abbrev Coh (k : Type) [Field k] (P : TopPair.{0}) (i : ℕ) :=
  P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) i

variable {k : Type} [Field k]
local notation "𝕜" => (ModuleCat.of k k)

private def second (Y : Type) [TopologicalSpace Y] :
    ContinuousMap.HomotopyEquiv (MilnorJoin Circle × Y) Y :=
  have := Lashof.contractible Circle
  (Homeomorph.prodComm (MilnorJoin Circle) Y).toHomotopyEquiv.trans
    (ContinuousMap.HomotopyEquiv.prodContractible Y (MilnorJoin Circle))

private theorem second_apply (Y : Type) [TopologicalSpace Y] (x : MilnorJoin Circle × Y) :
    second Y x = x.2 := by
  have := Lashof.contractible Circle
  change (ContinuousMap.HomotopyEquiv.prodContractible Y (MilnorJoin Circle)) (x.2,x.1) = _
  rw [ContinuousMap.HomotopyEquiv.prodContractible_toFun]
  rfl

omit [ContinuousSMul Circle X] in
private theorem width_total (i : ℕ) (hf : FiniteDimensional k (Coh k (underlying A) i)) :
    Width (PairLocalization.pull 𝕜 (TopCat.ofHom (totalIncl A))) i
      (finrank k (Coh k (underlying A) i)) := by
  have h := (width_iff k (underlying A) i (finrank k (Coh k (underlying A) i))).mpr ⟨hf,le_rfl⟩
  refine h.square (second A) (second X) fun z => ?_
  exact (second_apply X (totalIncl A z)).trans (congrArg Subtype.val (second_apply A z)).symm

/-- **tom Dieck III(4.18)**. The degree-n relative Borel Betti number
is bounded by the sum of the ordinary relative Betti numbers of the same
parity through n. No finiteness assumption is made on either space alone. -/
theorem dimension_borel_pair (hfin : ∀ i, FiniteDimensional k (Coh k (underlying A) i)) (n : ℕ) :
    FiniteDimensional k (Coh k (borel A) n) ∧
      finrank k (Coh k (borel A) n) ≤
        ∑ i ∈ Finset.range (n+1) with i % 2 = n % 2, finrank k (Coh k (underlying A) i) :=
  (width_iff k (borel A) n _).mp
    (width_principal principal (incl A) (totalIncl A) (incl_embedding A) (total_embedding A)
      (mem_total_iff A) (fun i => finrank k (Coh k (underlying A) i))
      (fun i => width_total A i (hfin i)) n)

end TopComb.CircleRelative
