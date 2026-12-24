module

public import TopComb.KTheory.EquivariantPeriodicity.IndexMap
public import TopComb.KTheory.EquivariantThom.IndexExistence

/-!
# The index homomorphism `K_G(X × S) → K_G(X)` of a quantized space

Let `P` be a `G`-space with an invariant quantization over `S`, and let `X` be a compact `G`-space.
The classes of the bundles of an index sequence of a bundle `E` over `X × S` define a germ at
infinity of sequences in `K_G(X)`, which depends only on the class of `E`. This gives a homomorphism
`TopComb.EquivariantThom.indexK` from `K_G(X × S)` to the group of germs of sequences in `K_G(X)`.

* `TopComb.EquivariantThom.indexK_mul`: the index is linear over `K_G(X)`.
* `TopComb.EquivariantThom.indexK_pull`: the index is natural in `X`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology MeasureTheory Filter
open scoped Classical MonoidalCategory

namespace TopComb.EquivariantThom

open BurnsideRing ContinuousBundle Quantization

universe u v w

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [MulAction G X]
  {P S : Type} [TopologicalSpace P] [MeasureSpace P] [TopologicalSpace S] [Quantization P S]
  [CompactProbabilitySpace P] [MulAction G P] [MulAction G S] [Invariant G P]

/-! ### The index homomorphism -/

section Index

variable [CompactSpace X]

variable (P) in
/-- A choice of an index sequence for each bundle over `X × S`. -/
def indexBundle (E : ContinuousBundle G (X × S)) : ℕ → ContinuousBundle G X :=
  (exists_isIndex P E).choose

variable (P) in
theorem isIndex_indexBundle (E : ContinuousBundle G (X × S)) :
    IsIndex P E (indexBundle P E) := (exists_isIndex P E).choose_spec

/-- The germs of two index sequences of the same bundle agree. -/
theorem IsIndex.bundleGerm_eq {E : ContinuousBundle G (X × S)}
    {F F' : ℕ → ContinuousBundle G X} (h : IsIndex P E F) (h' : IsIndex P E F') :
    bundleGerm F = bundleGerm F' :=
  Germ.coe_eq.2 ((h.eventually_nonempty_iso h').mono fun _ ⟨e⟩ ↦ SplitK0.of_congr e)

variable (P) in
/-- The germ of the classes of an index sequence, as an additive invariant. -/
def indexInvariant : SplitK0.AdditiveInvariant (ContinuousBundle G (X × S))
    (Germ (atTop : Filter ℕ) (ContinuousK G X)) where
  obj E := bundleGerm (indexBundle P E)
  map_iso E E' e := ((isIndex_indexBundle P E).of_iso e).bundleGerm_eq (isIndex_indexBundle P E')
  map_biprod E E' := by
    refine ((isIndex_indexBundle P (E ⊞ E')).bundleGerm_eq
      ((isIndex_indexBundle P E).biprod (isIndex_indexBundle P E'))).trans ?_
    exact congrArg (Germ.ofFun (l := (atTop : Filter ℕ)))
      (funext fun n ↦ SplitK0.of_biprod _ _)

variable (P) in
/-- **The index homomorphism** from `K_G(X × S)` to the germs at infinity of sequences in
`K_G(X)`. -/
def indexK : ContinuousK G ((X × S)) →+ Germ (atTop : Filter ℕ) (ContinuousK G X) :=
  SplitK0.lift (indexInvariant P)

theorem indexK_of {E : ContinuousBundle G (X × S)} {F : ℕ → ContinuousBundle G X}
    (h : IsIndex P E F) : indexK P (SplitK0.of E) = bundleGerm F :=
  (SplitK0.lift_of (indexInvariant P) E).trans ((isIndex_indexBundle P E).bundleGerm_eq h)

/-- The index is linear over `K_G(X)`. -/
theorem indexK_mul (a : ContinuousK G X) (b : ContinuousK G ((X × S))) :
    indexK P (pullContinuousK (baseFst G X S) continuous_baseFst a * b) =
      (a : Germ (atTop : Filter ℕ) (ContinuousK G X)) * indexK P b := by
  let L : ContinuousK G X →+ ContinuousK G ((X × S)) →+
      Germ (atTop : Filter ℕ) (ContinuousK G X) :=
    ((AddMonoidHom.compHom (indexK P)).comp AddMonoidHom.mul).comp
      (pullContinuousK (baseFst G X S) continuous_baseFst).toAddMonoidHom
  let c : ContinuousK G X →+ Germ (atTop : Filter ℕ) (ContinuousK G X) :=
    { toFun a := (a : Germ (atTop : Filter ℕ) (ContinuousK G X))
      map_zero' := rfl
      map_add' _ _ := rfl }
  let R : ContinuousK G X →+ ContinuousK G ((X × S)) →+
      Germ (atTop : Filter ℕ) (ContinuousK G X) :=
    (AddMonoidHom.compl₂ AddMonoidHom.mul (indexK P)).comp c
  have h : L = R := by
    refine SplitK0.hom_ext fun M ↦ SplitK0.hom_ext fun E ↦ ?_
    change indexK P (pullContinuousK (baseFst G X S) continuous_baseFst (SplitK0.of M) *
      SplitK0.of E) = (SplitK0.of M : ContinuousK G X) * indexK P (SplitK0.of E)
    rw [pullContinuousK_of, SplitK0.of_mul_of, indexK_of ((isIndex_indexBundle P E).tensor M),
      indexK_of (isIndex_indexBundle P E)]
    exact congrArg (Germ.ofFun (l := (atTop : Filter ℕ)))
      (funext fun n ↦ (SplitK0.of_mul_of _ _).symm)
  exact DFunLike.congr_fun (DFunLike.congr_fun h a) b

variable {X' : Type w} [TopologicalSpace X'] [MulAction G X'] [CompactSpace X']

/-- The index is natural in `X`. -/
theorem indexK_pull (f : X' →[G] X) (hf : Continuous f) (b : ContinuousK G ((X × S))) :
    indexK P (pullContinuousK (prodMap S f) (continuous_prodMap f hf) b) =
      (indexK P b).map (pullContinuousK f hf) := by
  let m : Germ (atTop : Filter ℕ) (ContinuousK G X) →+ Germ (atTop : Filter ℕ) (ContinuousK G X') :=
    { toFun := Germ.map (pullContinuousK f hf)
      map_zero' := congrArg (Germ.ofFun (l := (atTop : Filter ℕ)))
        (funext fun _ ↦ map_zero (pullContinuousK f hf))
      map_add' a b := by
        induction a using Germ.inductionOn with | _ a
        induction b using Germ.inductionOn with | _ b
        exact congrArg (Germ.ofFun (l := (atTop : Filter ℕ)))
          (funext fun n ↦ map_add (pullContinuousK f hf) (a n) (b n)) }
  have h : (indexK P).comp (pullContinuousK (prodMap S f)
      (continuous_prodMap f hf)).toAddMonoidHom = m.comp (indexK P) := by
    refine SplitK0.hom_ext fun E ↦ ?_
    change indexK P (pullContinuousK (prodMap S f) (continuous_prodMap f hf) (SplitK0.of E)) =
      (indexK P (SplitK0.of E)).map (pullContinuousK f hf)
    rw [pullContinuousK_of, indexK_of ((isIndex_indexBundle P E).pull f hf),
      indexK_of (isIndex_indexBundle P E)]
    exact congrArg (Germ.ofFun (l := (atTop : Filter ℕ)))
      (funext fun n ↦ (pullContinuousK_of f hf _).symm)
  exact DFunLike.congr_fun h b

end Index

end TopComb.EquivariantThom
