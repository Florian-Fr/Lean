module

public import TopComb.PosetProducts.EulerCharacteristic
public import TopComb.PosetHomology.GroupAction
public import TopComb.PosetFibers.HomologyCohenMacaulay
public import TauCeti.RepresentationTheory.CharacterTable.Determined
public import TauCeti.RepresentationTheory.Induction.Character
public import TauCeti.RepresentationTheory.Rep.DirectSum.Character

/-!
# The fiber theorem for group actions

Let the finite group `G` act by order automorphisms on the finite posets `P` and `Q`, and let
`f : P → Q` be a monotone `G`-map. For `q ∈ Q` let `F_q` be the ordinal sum of `f⁻¹(Q_{≤q})` and
`Q_{>q}`. Its order complex is the join of the order complexes of the two posets, and the stabilizer
`G_q` acts on `F_q`.

* `TopComb.PosetProducts.FiberSum f q`: the poset `F_q` with the action of the stabilizer.
* `TopComb.PosetProducts.reducedEulerChar_fixed_eq`: the reduced Euler characteristics of the posets
  of the fixed points of `g ∈ G`, for every monotone `G`-map.
* `TopComb.PosetProducts.sum_character_eq_add_sum_fiberSum`: the alternating sums of the characters
  on the homology, for every monotone `G`-map.
* `TopComb.PosetProducts.character_eq_add_sum_fiberSum`: the characters in the top degree `d`, if
  the homology of `P`, `Q` and all `F_q` vanishes in the degrees below `d`.
* `TopComb.PosetProducts.nonempty_equiv_directSum_inducedFiberRep` (Björner, Wachs, Welker): in this
  case `H̃_d(P) ≅ H̃_d(Q) ⊕ ⨁_{q ∈ Q/G} Ind_{G_q}^G H̃_d(F_q)` over a field of characteristic zero.
* `TopComb.PosetProducts.nonempty_equiv_directSum_inducedFiberRep_of_isCohenMacaulay`: the version
  for a strictly monotone map to a Cohen–Macaulay poset `Q`.

The proof is by characters. By the Hopf trace formula the statements are about the Euler
characteristics of the fixed points, and `f` restricts to a monotone map `P^g → Q^g`. The
isomorphism is therefore not explicit.

## References

* A. Björner, M. L. Wachs, V. Welker, *Poset fiber theorems*, Trans. Amer. Math. Soc. 357 (2005),
  1877–1899.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti TopComb.Nerve
  TauCeti.AbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex MulAction

universe u w

namespace TopComb.PosetProducts

variable {G P Q : Type*} [Group G] [PartialOrder P] [PartialOrder Q] [MulAction G P] [MulAction G Q]

/-- The ordinal sum of the part `f⁻¹(Q_{≤q})` of `P` and of `Q_{>q}`. Its order complex is the join
of the order complexes of the two posets. -/
def FiberSum (f : P →[G] Q) (q : Q) : Type _ := {p // f p ≤ q} ⊕ₗ {q' // q < q'}

namespace FiberSum

variable (f : P →[G] Q) (q : Q)

instance : PartialOrder (FiberSum f q) :=
  inferInstanceAs (PartialOrder ({p // f p ≤ q} ⊕ₗ {q' // q < q'}))

instance [Finite P] [Finite Q] : Finite (FiberSum f q) :=
  inferInstanceAs (Finite ({p // f p ≤ q} ⊕ {q' // q < q'}))

variable [CovariantClass G P (· • ·) (· ≤ ·)] [CovariantClass G Q (· • ·) (· ≤ ·)]

theorem smul_lt_smul_of_covariant (g : G) {x y : Q} (h : x < y) : g • x < g • y :=
  lt_of_le_of_ne (smul_le_smul_of_covariant g h.le) fun he => h.ne (MulAction.injective g he)

variable {f q}

/-- An element of `G` maps the sum of the fiber for `q` to the sum of the fiber for `g • q`. -/
def smulMap (g : G) {q q' : Q} (h : g • q = q') : FiberSum f q → FiberSum f q' :=
  Sum.map (fun p => ⟨g • p.1, by
    rw [map_smul, ← h]
    exact smul_le_smul_of_covariant g p.2⟩)
    fun x => ⟨g • x.1, by
      rw [← h]
      exact smul_lt_smul_of_covariant g x.2⟩

theorem smulMap_le_iff (g : G) {q q' : Q} (h : g • q = q') {x y : FiberSum f q} :
    smulMap g h x ≤ smulMap g h y ↔ x ≤ y := by
  have hP (a b : P) : g • a ≤ g • b ↔ a ≤ b := ⟨fun h => by
    simpa using smul_le_smul_of_covariant g⁻¹ h, fun h => smul_le_smul_of_covariant g h⟩
  have hQ (a b : Q) : g • a ≤ g • b ↔ a ≤ b := ⟨fun h => by
    simpa using smul_le_smul_of_covariant g⁻¹ h, fun h => smul_le_smul_of_covariant g h⟩
  rcases x with x | x <;> rcases y with y | y
  · have h' : x ≤ y ↔ (toLex (Sum.inl x) : {p // f p ≤ q} ⊕ₗ {q' // q < q'}) ≤
      toLex (Sum.inl y) := Sum.Lex.inl_le_inl_iff.symm
    exact Sum.Lex.inl_le_inl_iff.trans ((hP x.1 y.1).trans h')
  · exact iff_of_true (Sum.Lex.inl_le_inr _ _) (Sum.Lex.inl_le_inr _ _)
  · exact iff_of_false Sum.Lex.not_inr_le_inl Sum.Lex.not_inr_le_inl
  · have h' : x ≤ y ↔ (toLex (Sum.inr x) : {p // f p ≤ q} ⊕ₗ {q' // q < q'}) ≤
      toLex (Sum.inr y) := Sum.Lex.inr_le_inr_iff.symm
    exact Sum.Lex.inr_le_inr_iff.trans ((hQ x.1 y.1).trans h')

/-- The stabilizer of `q` acts on the ordinal sum of the fiber and `Q_{>q}`. -/
instance : MulAction (stabilizer G q) (FiberSum f q) where
  smul g := smulMap g.1 g.2
  one_smul x := by
    rcases x with x | x
    · exact congrArg Sum.inl (Subtype.ext (one_smul G x.1))
    · exact congrArg Sum.inr (Subtype.ext (one_smul G x.1))
  mul_smul g h x := by
    rcases x with x | x
    · exact congrArg Sum.inl (Subtype.ext (mul_smul g.1 h.1 x.1))
    · exact congrArg Sum.inr (Subtype.ext (mul_smul g.1 h.1 x.1))

omit [PartialOrder P] [CovariantClass G P (· • ·) (· ≤ ·)] in
theorem smul_def (g : stabilizer G q) (x : FiberSum f q) : g • x = smulMap g.1 g.2 x := rfl

instance : CovariantClass (stabilizer G q) (FiberSum f q) (· • ·) (· ≤ ·) where
  elim g _ _ h := (smulMap_le_iff g.1 g.2).2 h

variable (f) in
/-- The map between the posets of the fixed points. -/
def fixedMap (hf : Monotone f) (g : G) : {p : P // g • p = p} →o {q : Q // g • q = q} where
  toFun p := ⟨f p.1, by rw [← map_smul, p.2]⟩
  monotone' _ _ h := hf h

/-- The fixed points in the ordinal sum of a fiber and `Q_{>q}`. -/
def fixedIso (hf : Monotone f) (g : G) (q : {q : Q // g • q = q}) :
    {x : FiberSum f q.1 // (⟨g, q.2⟩ : stabilizer G q.1) • x = x} ≃o
      ({p | fixedMap f hf g p ≤ q} ⊕ₗ Set.Ioi q) where
  toFun x := match x with
    | ⟨.inl p, h⟩ => toLex (.inl ⟨⟨p.1, congrArg Subtype.val (Sum.inl_injective h)⟩, p.2⟩)
    | ⟨.inr r, h⟩ => toLex (.inr ⟨⟨r.1, congrArg Subtype.val (Sum.inr_injective h)⟩, r.2⟩)
  invFun x := match x with
    | .inl p => ⟨.inl ⟨p.1.1, p.2⟩, congrArg Sum.inl (Subtype.ext p.1.2)⟩
    | .inr r => ⟨.inr ⟨r.1.1, r.2⟩, congrArg Sum.inr (Subtype.ext r.1.2)⟩
  left_inv x := by rcases x with ⟨p | r, h⟩ <;> rfl
  right_inv x := by rcases x with p | r <;> rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨x | x, hx⟩ <;> rcases y with ⟨y | y, hy⟩
    · have h : x ≤ y ↔ (toLex (Sum.inl x) : {p // f p ≤ q.1} ⊕ₗ {q' // q.1 < q'}) ≤
        toLex (Sum.inl y) := Sum.Lex.inl_le_inl_iff.symm
      exact Sum.Lex.inl_le_inl_iff.trans h
    · exact iff_of_true (Sum.Lex.inl_le_inr _ _) (Sum.Lex.inl_le_inr _ _)
    · exact iff_of_false Sum.Lex.not_inr_le_inl Sum.Lex.not_inr_le_inl
    · have h : x ≤ y ↔ (toLex (Sum.inr x) : {p // f p ≤ q.1} ⊕ₗ {q' // q.1 < q'}) ≤
        toLex (Sum.inr y) := Sum.Lex.inr_le_inr_iff.symm
      exact Sum.Lex.inr_le_inr_iff.trans h

/-- The fixed points for `q` and for `x • q` correspond to each other. -/
theorem reducedEulerChar_fixed_smul (g x : G) {q q' : Q} (hx : x • q = q') (hg : g • q' = q')
    (hg' : (x⁻¹ * g * x) • q = q) :
    (orderComplex {y : FiberSum f q' //
      (⟨g, hg⟩ : stabilizer G q') • y = y}).reducedEulerChar =
    (orderComplex {y : FiberSum f q //
      (⟨x⁻¹ * g * x, hg'⟩ : stabilizer G q) • y = y}).reducedEulerChar := by
  have hx' : x⁻¹ • q' = q := by rw [← hx, inv_smul_smul]
  have h₁ (y : FiberSum f q) : smulMap x⁻¹ hx' (smulMap x hx y) = y := by
    rcases y with y | y
    · exact congrArg Sum.inl (Subtype.ext (inv_smul_smul x y.1))
    · exact congrArg Sum.inr (Subtype.ext (inv_smul_smul x y.1))
  have h₂ (y : FiberSum f q') : smulMap x hx (smulMap x⁻¹ hx' y) = y := by
    rcases y with y | y
    · exact congrArg Sum.inl (Subtype.ext (smul_inv_smul x y.1))
    · exact congrArg Sum.inr (Subtype.ext (smul_inv_smul x y.1))
  have h₃ (y : FiberSum f q) : smulMap x hx ((⟨x⁻¹ * g * x, hg'⟩ : stabilizer G q) • y) =
      (⟨g, hg⟩ : stabilizer G q') • smulMap x hx y := by
    rcases y with y | y
    · exact congrArg Sum.inl (Subtype.ext (by
        change x • ((x⁻¹ * g * x) • y.1) = g • (x • y.1)
        simp only [smul_smul, mul_assoc, mul_inv_cancel_left]))
    · exact congrArg Sum.inr (Subtype.ext (by
        change x • ((x⁻¹ * g * x) • y.1) = g • (x • y.1)
        simp only [smul_smul, mul_assoc, mul_inv_cancel_left]))
  let e : FiberSum f q ≃o FiberSum f q' :=
    { toFun := smulMap x hx
      invFun := smulMap x⁻¹ hx'
      left_inv := h₁
      right_inv := h₂
      map_rel_iff' := smulMap_le_iff x hx }
  have h₄ (y : FiberSum f q) : (⟨g, hg⟩ : stabilizer G q') • e y = e y ↔
      (⟨x⁻¹ * g * x, hg'⟩ : stabilizer G q) • y = y := by
    rw [show (⟨g, hg⟩ : stabilizer G q') • e y =
      e ((⟨x⁻¹ * g * x, hg'⟩ : stabilizer G q) • y) from (h₃ y).symm]
    exact e.injective.eq_iff
  refine (reducedEulerChar_orderComplex_orderIso ?_).symm
  exact
    { toFun := fun y => ⟨e y.1, (h₄ y.1).2 y.2⟩
      invFun := fun y => ⟨e.symm y.1, (h₄ _).1 (by rw [e.apply_symm_apply]; exact y.2)⟩
      left_inv := fun y => Subtype.ext (e.symm_apply_apply y.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := e.map_rel_iff' }

end FiberSum

section Characters

variable [CovariantClass G P (· • ·) (· ≤ ·)] [CovariantClass G Q (· • ·) (· ≤ ·)]
  [Finite P] [Finite Q] (f : P →[G] Q)

omit [CovariantClass G P (· • ·) (· ≤ ·)] [Finite Q] in
/-- **The fixed points of an equivariant poset map.** For a monotone `G`-map `f : P → Q` of finite
posets and `g ∈ G`, the reduced Euler characteristic of `P^g` is the sum of that of `Q^g` and of
those of the fixed points in the ordinal sums of `f⁻¹(Q_{≤q})` and `Q_{>q}` for the fixed points `q`
of `g` in `Q`. -/
theorem reducedEulerChar_fixed_eq (hf : Monotone f) (g : G) [Fintype {q : Q // g • q = q}] :
    (orderComplex {p : P // g • p = p}).reducedEulerChar =
      (orderComplex {q : Q // g • q = q}).reducedEulerChar +
        ∑ q : {q : Q // g • q = q}, (orderComplex {x : FiberSum f q.1 //
          (⟨g, q.2⟩ : stabilizer G q.1) • x = x}).reducedEulerChar := by
  rw [reducedEulerChar_eq_add_sum_sumLex (FiberSum.fixedMap f hf g)]
  exact congrArg _ (Finset.sum_congr rfl fun q _ =>
    (reducedEulerChar_orderComplex_orderIso (FiberSum.fixedIso hf g q)).symm)

variable [Finite G] (k : Type*) [Field k]

/-- **The fiber theorem for group actions, alternating sums of characters.** Let the finite group
`G` act by order automorphisms on the finite posets `P` and `Q`, and let `f : P → Q` be a monotone
`G`-map. For `q ∈ Q` let `F_q` be the ordinal sum of `f⁻¹(Q_{≤q})` and `Q_{>q}`; the stabilizer
`G_q` acts on `F_q`. Let the posets be nonempty with chains of at most `N` elements. For `g ∈ G`,

`∑_d (-1) ^ d tr (g | H̃_d(P)) =
  ∑_d (-1) ^ d tr (g | H̃_d(Q)) + ∑_{q, g q = q} ∑_d (-1) ^ d tr (g | H̃_d(F_q))`.

There is no hypothesis on the connectivity of the fibers. -/
theorem sum_character_eq_add_sum_fiberSum (hf : Monotone f) [Nonempty P]
    [∀ q, Nonempty (FiberSum f q)] {N : ℕ} (hP : ∀ s ∈ orderComplex P, s.card ≤ N)
    (hQ : ∀ s ∈ orderComplex Q, s.card ≤ N)
    (hF : ∀ q, ∀ s ∈ orderComplex (FiberSum f q), s.card ≤ N) (g : G)
    [Fintype {q : Q // g • q = q}] :
    ∑ d ∈ Finset.range N, (-1 : k) ^ d * (posetHomologyRep k G P d).character g =
      ∑ d ∈ Finset.range N, (-1 : k) ^ d * (posetHomologyRep k G Q d).character g +
        ∑ q : {q : Q // g • q = q}, ∑ d ∈ Finset.range N, (-1 : k) ^ d *
          (posetHomologyRep k (stabilizer G q.1) (FiberSum f q.1) d).character ⟨g, q.2⟩ := by
  have : Nonempty Q := ‹Nonempty P›.map f
  rw [sum_character_posetHomologyRep k hP g, sum_character_posetHomologyRep k hQ g,
    reducedEulerChar_fixed_eq f hf g]
  push_cast
  exact congrArg _ (Finset.sum_congr rfl fun q _ =>
    (sum_character_posetHomologyRep k (hF q.1) (⟨g, q.2⟩ : stabilizer G q.1)).symm)

/-- **The fiber theorem for group actions, characters in the top degree.** Let the finite group `G`
act by order automorphisms on the finite posets `P` and `Q`, and let `f : P → Q` be a monotone
`G`-map. Suppose that the chains of `P`, of `Q` and of the ordinal sums `F_q` of `f⁻¹(Q_{≤q})` and
`Q_{>q}` have at most `d + 1` elements, and that the homology of these posets vanishes in the
degrees below `d`. For `g ∈ G`,

`tr (g | H̃_d(P)) = tr (g | H̃_d(Q)) + ∑_{q, g q = q} tr (g | H̃_d(F_q))`. -/
theorem character_eq_add_sum_fiberSum (hf : Monotone f) {d : ℕ}
    (hP : ∀ s ∈ orderComplex P, s.card ≤ d + 1) (hQ : ∀ s ∈ orderComplex Q, s.card ≤ d + 1)
    (hF : ∀ q, ∀ s ∈ orderComplex (FiberSum f q), s.card ≤ d + 1)
    (hP' : IsAcyclicBelow k (orderComplex P).toPreAbstractSimplicialComplex (d + 1))
    (hQ' : IsAcyclicBelow k (orderComplex Q).toPreAbstractSimplicialComplex (d + 1))
    (hF' : ∀ q, IsAcyclicBelow k (orderComplex (FiberSum f q)).toPreAbstractSimplicialComplex
      (d + 1)) (g : G) [Fintype {q : Q // g • q = q}] :
    (posetHomologyRep k G P d).character g = (posetHomologyRep k G Q d).character g +
      ∑ q : {q : Q // g • q = q},
        (posetHomologyRep k (stabilizer G q.1) (FiberSum f q.1) d).character ⟨g, q.2⟩ := by
  refine Eq.trans ?_ (congrArg _ (Finset.sum_congr rfl fun (q : {q : Q // g • q = q}) _ =>
    character_posetHomologyRep k (hF q.1) (hF' q.1) (⟨g, q.2⟩ : stabilizer G q.1)).symm)
  rw [character_posetHomologyRep k hP hP' g, character_posetHomologyRep k hQ hQ' g,
    reducedEulerChar_fixed_eq f hf g, ← Finset.mul_sum]
  push_cast
  ring

end Characters

/-! ### Induced representations -/

section Induced

/-- A sum over the elements of a group as a sum over an orbit. -/
theorem sum_smul_eq_card_stabilizer_mul {G X k : Type*} [Group G] [Fintype G] [MulAction G X]
    [CommSemiring k] (b : X) [Fintype (orbit G b)] (h : X → k) :
    ∑ x : G, h (x • b) = (Nat.card (stabilizer G b) : k) * ∑ y : orbit G b, h y.1 := by
  classical
  have hcard (y : orbit G b) :
      (Finset.univ.filter fun x : G => (⟨x • b, mem_orbit b x⟩ : orbit G b) = y).card =
        Nat.card (stabilizer G b) := by
    obtain ⟨_, z, rfl⟩ := y
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun x => ⟨z⁻¹ * x.1, ?_⟩
        invFun := fun s => ⟨z * s.1, Subtype.ext ?_⟩
        left_inv := fun x => Subtype.ext (mul_inv_cancel_left z x.1)
        right_inv := fun s => Subtype.ext (inv_mul_cancel_left z s.1) }
    · have hx : x.1 • b = z • b := congrArg Subtype.val x.2
      rw [mem_stabilizer_iff, mul_smul, hx, inv_smul_smul]
    · change (z * s.1) • b = z • b
      rw [mul_smul, s.2]
  rw [← Finset.sum_fiberwise (s := Finset.univ)
    (g := fun x : G => (⟨x • b, mem_orbit b x⟩ : orbit G b)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← hcard y, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun x hx =>
    congrArg h (congrArg Subtype.val (Finset.mem_filter.1 hx).2)

variable {G P Q : Type u} [Group G] [PartialOrder P] [PartialOrder Q] [MulAction G P]
  [MulAction G Q] [CovariantClass G P (· • ·) (· ≤ ·)] [CovariantClass G Q (· • ·) (· ≤ ·)]
  [Finite P] [Finite Q] [Finite G] (f : P →[G] Q) (k : Type u) [Field k] [CharZero k]

instance finiteDimensional_posetHomology (X : Type*) [PartialOrder X] [Finite X] (d : ℕ) :
    FiniteDimensional k (SetChain.RedHom k (augFaces (linearOrderComplex X)) d) := by
  have : Finite (LinearExtension X) := ‹Finite X›
  have : FiniteDimensional k (SetChain.cycles k (augFaces (linearOrderComplex X)) d) :=
    inferInstance
  exact Module.Finite.of_surjective _ (SetChain.homClass_surjective d)

/-- The representation of `G` that is induced from the representation of the stabilizer of `q` on
the homology of the ordinal sum of `f⁻¹(Q_{≤q})` and `Q_{>q}`. -/
def inducedFiberRep (d : ℕ) (q : Q) : FDRep k G :=
  TauCeti.indFDRep (S := stabilizer G q)
    (FDRep.of (posetHomologyRep k (stabilizer G q) (FiberSum f q) d))

/-- **The fiber theorem for group actions, induced representations** (Björner, Wachs, Welker). Let
the finite group `G` act by order automorphisms on the finite posets `P` and `Q`, and let
`f : P → Q` be a monotone `G`-map. For `q ∈ Q` let `F_q` be the ordinal sum of `f⁻¹(Q_{≤q})` and
`Q_{>q}`, whose order complex is the join of the order complexes. Suppose that the chains of `P`, of
`Q` and of the posets `F_q` have at most `d + 1` elements, and that the homology of these posets
vanishes in the degrees below `d`. Then there is an isomorphism of representations of `G`

`H̃_d(P) ≅ H̃_d(Q) ⊕ ⨁_{q ∈ Q/G} Ind_{G_q}^G H̃_d(F_q)`

over every field `k` of characteristic zero, where `G_q` is the stabilizer of `q`. -/
theorem nonempty_equiv_directSum_inducedFiberRep (hf : Monotone f) {d : ℕ}
    (hP : ∀ s ∈ orderComplex P, s.card ≤ d + 1) (hQ : ∀ s ∈ orderComplex Q, s.card ≤ d + 1)
    (hF : ∀ q, ∀ s ∈ orderComplex (FiberSum f q), s.card ≤ d + 1)
    (hP' : IsAcyclicBelow k (orderComplex P).toPreAbstractSimplicialComplex (d + 1))
    (hQ' : IsAcyclicBelow k (orderComplex Q).toPreAbstractSimplicialComplex (d + 1))
    (hF' : ∀ q, IsAcyclicBelow k (orderComplex (FiberSum f q)).toPreAbstractSimplicialComplex
      (d + 1)) :
    Nonempty ((posetHomologyRep k G P d).Equiv ((posetHomologyRep k G Q d).prod
      (Representation.directSum fun ω : orbitRel.Quotient G Q =>
        (inducedFiberRep f k d ω.out).ρ))) := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite (orbitRel.Quotient G Q)
  refine Representation.nonempty_equiv_of_character_eq _ _ (funext fun g => ?_)
  rw [Representation.char_prod, Representation.char_directSum,
    character_eq_add_sum_fiberSum f k hf hP hQ hF hP' hQ' hF' g]
  refine congrArg _ ?_
  let φ (g : G) (q : Q) : k := if h : g • q = q then
    (posetHomologyRep k (stabilizer G q) (FiberSum f q) d).character ⟨g, h⟩ else 0
  have hφ (g x : G) (q : Q) : φ (x⁻¹ * g * x) q = φ g (x • q) := by
    have hiff : (x⁻¹ * g * x) • q = q ↔ g • x • q = x • q := by
      rw [mul_smul, mul_smul, inv_smul_eq_iff]
    by_cases h : g • x • q = x • q
    · have h' := hiff.2 h
      simp only [φ]
      rw [dite_eq_left h, dite_eq_left h', character_posetHomologyRep k (hF _) (hF' _),
        character_posetHomologyRep k (hF _) (hF' _),
        FiberSum.reducedEulerChar_fixed_smul g x rfl h h']
    · simp only [φ]
      rw [dite_eq_right h, dite_eq_right fun h' => h (hiff.1 h')]
  have h₁ : ∑ q : {q : Q // g • q = q},
      (posetHomologyRep k (stabilizer G q.1) (FiberSum f q.1) d).character ⟨g, q.2⟩ =
        ∑ q, φ g q := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun q : Q => g • q = q,
      Finset.sum_eq_zero (s := Finset.univ.filter fun q : Q => ¬ g • q = q)
        fun q hq => dite_eq_right (Finset.mem_filter.1 hq).2, add_zero,
      Finset.sum_subtype _ (p := fun q : Q => g • q = q) fun q => by simp]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [φ]
    rw [dite_eq_left q.2]
  have h₂ (q : Q) : Representation.character (inducedFiberRep f k d q).ρ g =
      ∑ y : orbit G q, φ g y.1 := by
    have hu : (Nat.card (stabilizer G q) : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    refine (TauCeti.character_ind (isUnit_iff_ne_zero.2 hu) _ g).trans ?_
    rw [← mul_right_inj' hu, mul_inv_cancel_left₀ hu, ← sum_smul_eq_card_stabilizer_mul]
    exact Finset.sum_congr rfl fun x _ => hφ g x q
  rw [h₁, Finset.sum_congr rfl fun (ω : orbitRel.Quotient G Q) _ => h₂ ω.out,
    ← Fintype.sum_sigma' fun (ω : orbitRel.Quotient G Q) (y : orbit G ω.out) => φ g y.1]
  exact Fintype.sum_equiv (selfEquivSigmaOrbits G Q) _ _ fun q => rfl

/-! ### Cohen–Macaulay posets -/

/-- A strictly monotone map does not decrease the length of the chains. -/
theorem card_le_of_strictMono_map {X Y : Type*} [PartialOrder X] [PartialOrder Y] {h : X → Y}
    (hh : StrictMono h) {n : ℕ} (hY : ∀ s ∈ orderComplex Y, s.card ≤ n) :
    ∀ s ∈ orderComplex X, s.card ≤ n := by
  classical
  intro s hs
  obtain ⟨hne, hch⟩ := mem_orderComplex_iff'.1 hs
  have hinj : Set.InjOn h s := by
    intro x hx y hy hxy
    by_contra hne
    exact (hch x hx y hy).elim (fun h' => (hh (lt_of_le_of_ne h' hne)).ne hxy)
      fun h' => (hh (lt_of_le_of_ne h' (Ne.symm hne))).ne' hxy
  rw [← Finset.card_image_of_injOn hinj]
  refine hY _ (mem_orderComplex_iff'.2 ⟨hne.image h, fun x hx y hy => ?_⟩)
  obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
  exact (hch x hx' y hy').imp (fun h' => hh.monotone h') fun h' => hh.monotone h'

namespace FiberSum

omit [CovariantClass G P (· • ·) (· ≤ ·)] [CovariantClass G Q (· • ·) (· ≤ ·)]
  [Finite P] [Finite Q] [Finite G] in
/-- The map from `F_q` to `Q` that is `f` on the fiber. -/
theorem exists_strictMono (hf : StrictMono f) (q : Q) :
    ∃ h : FiberSum f q → Q, StrictMono h := by
  refine ⟨Sum.elim (fun p => f p.1) fun r => r.1, fun x y hxy => ?_⟩
  rcases x with x | x <;> rcases y with y | y
  · have h : (toLex (Sum.inl x) : {p // f p ≤ q} ⊕ₗ {q' // q < q'}) < toLex (Sum.inl y) := hxy
    have h' : x < y := Sum.Lex.inl_lt_inl_iff.1 h
    exact hf h'
  · exact lt_of_le_of_lt x.2 y.2
  · exact (Sum.Lex.not_inr_lt_inl hxy).elim
  · have h : (toLex (Sum.inr x) : {p // f p ≤ q} ⊕ₗ {q' // q < q'}) < toLex (Sum.inr y) := hxy
    have h' : x < y := Sum.Lex.inr_lt_inr_iff.1 h
    exact h'

omit [CovariantClass G P (· • ·) (· ≤ ·)] [CovariantClass G Q (· • ·) (· ≤ ·)]
  [Finite P] [Finite G] [CharZero k] in
theorem isAcyclicBelow_orderComplex [DecidableEq Q] {d : ℕ} (q : Q)
    (hQ : IsCohenMacaulay k (orderComplex Q).toPreAbstractSimplicialComplex)
    (hd : IsPure (orderComplex Q).toPreAbstractSimplicialComplex d)
    (hfib : IsAcyclicBelowDim k (orderComplex {p // f p ≤ q}).toPreAbstractSimplicialComplex)
    (hdim : ∀ ρ ∈ orderComplex Q, (∀ x ∈ ρ, x ≤ q) →
      ∃ σ ∈ orderComplex {p // f p ≤ q}, ρ.card ≤ σ.card) :
    IsAcyclicBelow k (orderComplex (FiberSum f q)).toPreAbstractSimplicialComplex (d + 1) := by
  classical
  have := Fintype.ofFinite Q
  have hioi : IsAcyclicBelowDim k (orderComplex {q' // q < q'}).toPreAbstractSimplicialComplex :=
    (isCohenMacaulay_orderComplex_Ioi (fun τ _ => τ.card_le_univ) hQ q).isAcyclicBelowDim
  have hj : IsAcyclicBelowDim k
      (orderComplex ({p // f p ≤ q} ⊕ₗ {q' // q < q'})).toPreAbstractSimplicialComplex := by
    rw [← map_join_orderComplex_sumLex, isAcyclicBelowDim_map_iff toLex.injective]
    exact hfib.join hioi
  obtain ⟨ρ, hρ, hqρ, hρd⟩ := hd.exists_coface ((orderComplex Q).singleton_mem q)
  obtain ⟨-, hch⟩ := mem_orderComplex_iff.1 hρ
  have hq : q ∈ ρ := hqρ (Finset.mem_singleton_self q)
  obtain ⟨σ, hσ, hσc⟩ := hdim (ρ.filter (· ≤ q))
    (mem_orderComplex_iff.2 ⟨⟨q, Finset.mem_filter.2 ⟨hq, le_rfl⟩⟩,
      hch.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))⟩)
    fun x hx => (Finset.mem_filter.1 hx).2
  have ht : (ρ.subtype (q < ·)).card = (ρ.filter fun x => ¬ x ≤ q).card := by
    rw [Finset.card_subtype]
    refine congrArg _ (Finset.filter_congr fun x hx => ⟨not_le_of_gt, fun h => ?_⟩)
    have h' : q ≤ x := (hch.total hx hq).resolve_left h
    exact lt_of_le_of_ne h' fun he => h he.ge
  have hsum := Finset.card_filter_add_card_filter_not (s := ρ) (· ≤ q)
  have ht' : IsChain (· ≤ ·) ((ρ.subtype (q < ·) : Finset {q' // q < q'}) : Set {q' // q < q'}) :=
    fun x hx y hy h => hch (Finset.mem_subtype.1 hx) (Finset.mem_subtype.1 hy)
      fun h' => h (Subtype.ext h')
  obtain ⟨τ, hτ, hτc⟩ := exists_mem_orderComplex_sumLex (mem_orderComplex_iff.1 hσ).2 ht'
    (by omega)
  exact (hj τ hτ).mono (by omega)

end FiberSum

/-- **The fiber theorem for group actions and Cohen–Macaulay posets.** Let the finite group `G` act
by order automorphisms on the finite posets `P` and `Q ≠ ∅`, and let `f : P → Q` be a strictly
monotone `G`-map. Suppose that `Q` is Cohen–Macaulay over the field `k` of characteristic zero and
pure of dimension `d`, that for every `q` the homology of `f⁻¹(Q_{≤q})` vanishes below the
dimension, and that every chain of `Q_{≤q}` has at most as many elements as some chain of
`f⁻¹(Q_{≤q})`. Then there is an isomorphism of representations of `G`

`H̃_d(P) ≅ H̃_d(Q) ⊕ ⨁_{q ∈ Q/G} Ind_{G_q}^G H̃_d(F_q)`,

where the order complex of `F_q` is the join of those of `f⁻¹(Q_{≤q})` and `Q_{>q}`. -/
theorem nonempty_equiv_directSum_inducedFiberRep_of_isCohenMacaulay [DecidableEq Q] [Nonempty Q]
    (hf : StrictMono f) {d : ℕ}
    (hQ : IsCohenMacaulay k (orderComplex Q).toPreAbstractSimplicialComplex)
    (hd : IsPure (orderComplex Q).toPreAbstractSimplicialComplex d)
    (hfib : ∀ q, IsAcyclicBelowDim k
      (orderComplex {p // f p ≤ q}).toPreAbstractSimplicialComplex)
    (hdim : ∀ q, ∀ ρ ∈ orderComplex Q, (∀ x ∈ ρ, x ≤ q) →
      ∃ σ ∈ orderComplex {p // f p ≤ q}, ρ.card ≤ σ.card) :
    Nonempty ((posetHomologyRep k G P d).Equiv ((posetHomologyRep k G Q d).prod
      (Representation.directSum fun ω : orbitRel.Quotient G Q =>
        (inducedFiberRep f k d ω.out).ρ))) := by
  classical
  have hQd : ∀ s ∈ orderComplex Q, s.card ≤ d + 1 := fun s hs => hd.card_le hs
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  obtain ⟨ρ, hρ, -, hρd⟩ := hd.exists_coface ((orderComplex Q).singleton_mem q₀)
  obtain ⟨hne, hch⟩ := mem_orderComplex_iff.1 hρ
  obtain ⟨m, hm, hmax⟩ := IsChain.exists_isGreatest hch ρ.finite_toSet hne
  obtain ⟨σ, hσ, hσc⟩ := hdim m ρ hρ fun x hx => hmax hx
  have hσP : σ.map (Function.Embedding.subtype _) ∈ orderComplex P := by
    obtain ⟨hne, hch⟩ := mem_orderComplex_iff'.1 hσ
    refine mem_orderComplex_iff'.2 ⟨hne.map, fun x hx y hy => ?_⟩
    obtain ⟨x, hx', rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨y, hy', rfl⟩ := Finset.mem_map.1 hy
    exact hch x hx' y hy'
  have hP := isAcyclicBelowDim_of_fibers (R := k) (⟨f, hf.monotone⟩ : P →o Q) hf hQ
    (fun q => isAcyclicBelowDim_orderComplex_coe_iff.1 (hfib q)) (fun q ρ hρ => by
      obtain ⟨σ, hσ, hσc⟩ := hdim q ρ hρ.1 fun x hx => hρ.2 hx
      obtain ⟨hne, hch⟩ := mem_orderComplex_iff'.1 hσ
      refine ⟨σ.map (Function.Embedding.subtype _), ⟨mem_orderComplex_iff'.2 ⟨hne.map,
        fun x hx y hy => ?_⟩, fun x hx => ?_⟩, by rwa [Finset.card_map]⟩
      · obtain ⟨x, hx', rfl⟩ := Finset.mem_map.1 hx
        obtain ⟨y, hy', rfl⟩ := Finset.mem_map.1 hy
        exact hch x hx' y hy'
      · obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hx
        exact x.2)
  refine nonempty_equiv_directSum_inducedFiberRep f k hf.monotone
    (card_le_of_strictMono_map hf hQd) hQd (fun q => ?_) ((hP _ hσP).mono ?_)
    ((hQ.isAcyclicBelow hρ).mono hρd.ge)
    fun q => FiberSum.isAcyclicBelow_orderComplex f k q hQ hd (hfib q) (hdim q)
  · obtain ⟨h, hh⟩ := FiberSum.exists_strictMono f hf q
    exact card_le_of_strictMono_map hh hQd
  · rw [Finset.card_map]
    omega

end Induced

end TopComb.PosetProducts
