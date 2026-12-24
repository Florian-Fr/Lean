module

public import TopComb.KTheory.EquivariantProducts.IntegralProducts

/-!
# External products of the equivariant K-groups of pairs

Let `G` be a finite group. For compact Hausdorff `G`-spaces `X`, `Y` and closed `G`-subspaces
`A ⊆ X`, `B ⊆ Y` the space `(X × Y)/(X × B ∪ A × Y)` is `X/A ∧ Y/B`
(`TopComb.isIso_prodQuot`). Hence the products of the reduced groups give **external products**
`K_G^m(X, A) × K_G^n(Y, B) → K_G^{m+n}(X × Y, X × B ∪ A × Y)`, `m, n ∈ ℤ`
(`TopComb.integralKMul`). They are bilinear over `R(G)`, natural
(`TopComb.integralKMap_integralKMul`), associative (`TopComb.integralKMul_assoc`), graded
commutative (`TopComb.integralKMul_comm`), and compatible with the periodicity isomorphisms
(`TopComb.integralKBott_integralKMul_left`, `_right`).

The connecting homomorphism `δ : K_G^n(A) → K_G^{n+1}(X, A)` of the long exact sequence satisfies
`δ(y · a) = y · δ(a)` (`TopComb.integralKBoundary_integralKMul_right`) and
`δ(a · y) = (-1)ⁿ δ(a) · y` for `y ∈ K_G^n(Y)` (`TopComb.integralKBoundary_integralKMul_left`).

Compare T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV.10, p. 291, and G. Segal,
*Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §§2–3.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Set

universe u v

namespace TopComb

open BurnsideRing PointedGSpace GTopPair

variable {G : Type u} [Group G] [TopologicalSpace G]

/-! ### Products of pairs -/

namespace GTopPair

/-- **The product of pairs** `(X, A) × (Y, B) = (X × Y, X × B ∪ A × Y)`. -/
abbrev pairProd (P Q : GTopPair G) : GTopPair G where
  carrier := P.carrier × Q.carrier
  sub :=
    { carrier := {p | p.1 ∈ P.sub ∨ p.2 ∈ Q.sub}
      smul_mem' := fun g _ hp ↦ hp.imp (P.sub.smul_mem g) (Q.sub.smul_mem g) }

theorem isClosed_pairProd {P Q : GTopPair G} (hP : IsClosed (P.sub : Set P.carrier))
    (hQ : IsClosed (Q.sub : Set Q.carrier)) :
    IsClosed ((pairProd P Q).sub : Set (pairProd P Q).carrier) :=
  (hP.preimage continuous_fst).union (hQ.preimage continuous_snd)

variable {P Q R P' Q' : GTopPair G}

/-- The product of two maps of pairs. -/
def pairProdMap (f : P ⟶ P') (g : Q ⟶ Q') : pairProd P Q ⟶ pairProd P' Q' where
  toMap := ⟨⟨fun p ↦ (f.toMap p.1, g.toMap p.2), (f.toMap.continuous.comp continuous_fst).prodMk
    (g.toMap.continuous.comp continuous_snd)⟩, fun s p ↦ Prod.ext (f.toMap.map_smul s p.1)
      (g.toMap.map_smul s p.2)⟩
  mapsTo _ hp := hp.imp (f.mapsTo _) (g.mapsTo _)

theorem pairProdMap_apply (f : P ⟶ P') (g : Q ⟶ Q') (p : P.carrier × Q.carrier) :
    (pairProdMap f g).toMap p = (f.toMap p.1, g.toMap p.2) := rfl

variable (P Q R) in
/-- The exchange `(X, A) × (Y, B) → (Y, B) × (X, A)`. -/
def pairProdSwap : pairProd P Q ⟶ pairProd Q P where
  toMap := ⟨⟨Prod.swap, continuous_swap⟩, fun _ _ ↦ rfl⟩
  mapsTo _ hp := hp.symm

variable (P Q R) in
/-- The associativity `(X, A) × ((Y, B) × (Z, C)) → ((X, A) × (Y, B)) × (Z, C)`. -/
def pairProdAssoc : pairProd P (pairProd Q R) ⟶ pairProd (pairProd P Q) R where
  toMap := ⟨⟨fun p ↦ ((p.1, p.2.1), p.2.2), by fun_prop⟩, fun _ _ ↦ rfl⟩
  mapsTo _ hp := or_assoc.2 hp

/-- Pointed maps on the quotient `X/A` agree if they agree on the image of `X`. -/
theorem quotSpace_hom_ext {B : PointedGSpace.{u} G} {f g : P.quotSpace ⟶ B}
    (h : ∀ x, (map f).1 (Collapse.mk _ x) = (map g).1 (Collapse.mk _ x)) : f = g :=
  hom_ext_apply fun z ↦ Collapse.induction (p := fun z ↦ (map f).1 z = (map g).1 z) h
    ((map f).2.trans (map g).2.symm) z

variable (P Q) in
/-- **The map** `(X × Y)/(X × B ∪ A × Y) → X/A ∧ Y/B`. -/
def prodQuot : (pairProd P Q).quotSpace ⟶ P.quotSpace.smash Q.quotSpace :=
  ⟨Collapse.descendEquivariant (y₀ := (P.quotSpace.smash Q.quotSpace).pt)
    ⟨⟨fun p ↦ smk (A := P.quotSpace) (B := Q.quotSpace) (Collapse.mk _ p.1) (Collapse.mk _ p.2),
      Collapse.continuous_mk.comp ((Collapse.continuous_mk.comp continuous_fst).prodMk
        (Collapse.continuous_mk.comp continuous_snd))⟩, fun _ _ ↦ rfl⟩
    (P.quotSpace.smash Q.quotSpace).smul_pt fun p hp ↦ hp.elim
      (fun h ↦ (congrArg (fun a ↦ smk (A := P.quotSpace) (B := Q.quotSpace) a
        (Collapse.mk _ p.2)) (Collapse.mk_of_mem h)).trans (Smash.mk_left _))
      fun h ↦ (congrArg (fun b ↦ smk (A := P.quotSpace) (B := Q.quotSpace) (Collapse.mk _ p.1) b)
        (Collapse.mk_of_mem h)).trans (Smash.mk_right _), rfl⟩

theorem prodQuot_mk (x : P.carrier) (y : Q.carrier) :
    (map (prodQuot P Q)).1 (Collapse.mk _ (x, y)) =
      smk (A := P.quotSpace) (B := Q.quotSpace) (Collapse.mk _ x) (Collapse.mk _ y) := rfl

theorem prodQuot_bijective : Function.Bijective (map (prodQuot P Q)).1 := by
  have h0 (p : P.carrier × Q.carrier) (h : (map (prodQuot P Q)).1 (Collapse.mk _ p) =
      (P.quotSpace.smash Q.quotSpace).pt) : p ∈ (pairProd P Q).sub :=
    (smk_eq_pt_iff.1 h).imp Collapse.mk_eq_pt_iff.1 Collapse.mk_eq_pt_iff.1
  constructor
  · intro z w hzw
    rcases Collapse.mk_or_pt z with ⟨p, rfl⟩ | rfl <;>
      rcases Collapse.mk_or_pt w with ⟨q, rfl⟩ | rfl
    · by_cases hp : p ∈ (pairProd P Q).sub
      · have hq := h0 q (hzw.symm.trans ((congrArg _ (Collapse.mk_of_mem hp)).trans rfl))
        rw [Collapse.mk_of_mem hp, Collapse.mk_of_mem hq]
      · obtain ⟨h1, h2⟩ := (smk_eq_iff (A := P.quotSpace) (B := Q.quotSpace)
          (fun h ↦ hp (.inl (Collapse.mk_eq_pt_iff.1 h)))
          fun h ↦ hp (.inr (Collapse.mk_eq_pt_iff.1 h))).1 hzw
        have h3 := (Collapse.mk_eq_mk_iff fun h ↦ hp (.inl h)).1 h1
        have h4 := (Collapse.mk_eq_mk_iff fun h ↦ hp (.inr h)).1 h2
        rw [Prod.ext h3 h4]
    · exact Collapse.mk_of_mem (h0 p hzw)
    · exact (Collapse.mk_of_mem (h0 q hzw.symm)).symm
    · rfl
  · intro z
    obtain ⟨a, b, rfl⟩ := smk_surjective z
    rcases Collapse.mk_or_pt a with ⟨x, rfl⟩ | rfl
    · rcases Collapse.mk_or_pt b with ⟨y, rfl⟩ | rfl
      · exact ⟨Collapse.mk _ (x, y), rfl⟩
      · exact ⟨Collapse.pt _, (Smash.mk_right _).symm⟩
    · exact ⟨Collapse.pt _, (Smash.mk_left _).symm⟩

/-- **`(X × Y)/(X × B ∪ A × Y) ≅ X/A ∧ Y/B`** for compact Hausdorff pairs. -/
theorem isIso_prodQuot [CompactSpace P.carrier] [T2Space P.carrier] [CompactSpace Q.carrier]
    [T2Space Q.carrier] (hP : IsClosed (P.sub : Set P.carrier))
    (hQ : IsClosed (Q.sub : Set Q.carrier)) : IsIso (prodQuot P Q) := by
  have h1 := (isCompactT2_quotSpace (pairProd P Q) (isClosed_pairProd hP hQ)).compactSpace
  have h2 := ((isCompactT2_quotSpace P hP).smash (isCompactT2_quotSpace Q hQ)).t2Space
  let e := Equiv.ofBijective (map (prodQuot P Q)).1 prodQuot_bijective
  have he : Continuous e := (map (prodQuot P Q)).1.continuous
  let E := he.homeoOfEquivCompactToT2
  let r : P.quotSpace.smash Q.quotSpace ⟶ (pairProd P Q).quotSpace :=
    ⟨⟨⟨E.symm, E.symm.continuous⟩, fun g z ↦ e.symm_apply_eq.2
      (((map (prodQuot P Q)).1.map_smul g (e.symm z)).trans
        (congrArg (g • ·) (e.apply_symm_apply z))).symm⟩, e.symm_apply_eq.2 rfl⟩
  exact ⟨r, hom_ext_apply fun z ↦ e.symm_apply_apply z, hom_ext_apply fun z ↦ e.apply_symm_apply z⟩

theorem prodQuot_naturality (f : P ⟶ P') (g : Q ⟶ Q') :
    quotSpaceMap (pairProdMap f g) ≫ prodQuot P' Q' =
      prodQuot P Q ≫ smashHom (quotSpaceMap f) (quotSpaceMap g) :=
  quotSpace_hom_ext fun _ ↦ rfl

theorem prodQuot_swap : quotSpaceMap (pairProdSwap P Q) ≫ prodQuot Q P =
    prodQuot P Q ≫ swapHom P.quotSpace Q.quotSpace := quotSpace_hom_ext fun _ ↦ rfl

theorem prodQuot_assoc [LocallyCompactSpace P.quotSpace] :
    (quotSpaceMap (pairProdAssoc P Q R) ≫ prodQuot (pairProd P Q) R) ≫
        smashHom (prodQuot P Q) (𝟙 R.quotSpace) =
      (prodQuot P (pairProd Q R) ≫ smashHom (𝟙 P.quotSpace) (prodQuot Q R)) ≫
        assocHom P.quotSpace Q.quotSpace R.quotSpace := quotSpace_hom_ext fun _ ↦ rfl

end GTopPair

/-! ### External products -/

section Products

variable [Finite G]

section Definition

variable {m n k : ℤ} (h : m + n = k) {P Q : GTopPair G} [CompactSpace P.carrier]
  [T2Space P.carrier] (hP : IsClosed (P.sub : Set P.carrier)) [CompactSpace Q.carrier]
  [T2Space Q.carrier] (hQ : IsClosed (Q.sub : Set Q.carrier))

/-- **The external product** `K_G^m(X, A) × K_G^n(Y, B) → K_G^{m+n}(X × Y, X × B ∪ A × Y)`,
`m, n ∈ ℤ`. -/
def integralKMul : integralK m P →ₗ[repRing ℂ G] integralK n Q →ₗ[repRing ℂ G]
    integralK k (pairProd P Q) :=
  (integralMul h (isCompactT2_quotSpace P hP) (isCompactT2_quotSpace Q hQ)).compr₂
    (suspensionKMap k.natAbs (prodQuot P Q))

theorem integralKMul_apply (x : integralK m P) (y : integralK n Q) : integralKMul h hP hQ x y =
    suspensionKMap k.natAbs (prodQuot P Q)
      (integralMul h (isCompactT2_quotSpace P hP) (isCompactT2_quotSpace Q hQ) x y) := rfl

omit [Finite G] [TopologicalSpace G] in
theorem suspensionKMap_comp_apply (n : ℕ) {X Y Z : PointedGSpace.{u} G} (f : X ⟶ Y) (g : Y ⟶ Z)
    (z : suspensionK n Z) :
    suspensionKMap n f (suspensionKMap n g z) = suspensionKMap n (f ≫ g) z := by
  rw [suspensionKMap, reducedKMap_comp_apply, ← Functor.map_comp]

omit [Finite G] [TopologicalSpace G] in
theorem suspensionKMap_id_apply (n : ℕ) (X : PointedGSpace.{u} G) (z : suspensionK n X) :
    suspensionKMap n (𝟙 X) z = z := by
  rw [suspensionKMap, CategoryTheory.Functor.map_id, reducedKMap_id]
  rfl

omit [Finite G] in
theorem integralKMap_eq_suspensionKMap (m : ℤ) {P Q : GTopPair G} (f : P ⟶ Q)
    (y : integralK m Q) : integralKMap m f y = suspensionKMap m.natAbs (quotSpaceMap f) y := rfl

/-- **The external products are natural** for maps of pairs. -/
theorem integralKMap_integralKMul {P' Q' : GTopPair G} [CompactSpace P'.carrier]
    [T2Space P'.carrier] (hP' : IsClosed (P'.sub : Set P'.carrier)) [CompactSpace Q'.carrier]
    [T2Space Q'.carrier] (hQ' : IsClosed (Q'.sub : Set Q'.carrier)) (f : P ⟶ P') (g : Q ⟶ Q')
    (x : integralK m P') (y : integralK n Q') :
    integralKMap k (pairProdMap f g) (integralKMul h hP' hQ' x y) =
      integralKMul h hP hQ (integralKMap m f x) (integralKMap n g y) := by
  rw [integralKMul_apply, integralKMul_apply, integralKMap_eq_suspensionKMap,
    suspensionKMap_comp_apply, prodQuot_naturality, ← suspensionKMap_comp_apply,
    reducedKMap_integralMul h (isCompactT2_quotSpace P hP) (isCompactT2_quotSpace Q hQ)]
  rfl

/-- **The external products are associative**, under the homeomorphism
`X × (Y × Z) ≅ (X × Y) × Z`. -/
theorem integralKMul_assoc {R : GTopPair G} [CompactSpace R.carrier] [T2Space R.carrier]
    (hR : IsClosed (R.sub : Set R.carrier)) {p a b q : ℤ} (h₁ : m + n = a) (h₂ : a + p = q)
    (h₃ : n + p = b) (h₄ : m + b = q) (x : integralK m P) (y : integralK n Q)
    (z : integralK p R) :
    integralKMap q (pairProdAssoc P Q R)
        (integralKMul h₂ (isClosed_pairProd hP hQ) hR (integralKMul h₁ hP hQ x y) z) =
      integralKMul h₄ hP (isClosed_pairProd hQ hR) x (integralKMul h₃ hQ hR y z) := by
  have hp := isCompactT2_quotSpace P hP
  have hq := isCompactT2_quotSpace Q hQ
  have hr := isCompactT2_quotSpace R hR
  have := hp.compactSpace
  have := hp.t2Space
  have e1 := reducedKMap_integralMul h₂ (isCompactT2_quotSpace _ (isClosed_pairProd hP hQ)) hr
    (hp.smash hq) hr (prodQuot P Q) (𝟙 _) (integralMul h₁ hp hq x y) z
  have e2 := reducedKMap_integralMul h₄ hp (isCompactT2_quotSpace _ (isClosed_pairProd hQ hR))
    hp (hq.smash hr) (𝟙 _) (prodQuot Q R) x (integralMul h₃ hq hr y z)
  rw [suspensionKMap_id_apply] at e1 e2
  rw [integralKMul_apply, integralKMul_apply, integralKMul_apply, integralKMul_apply, ← e1, ← e2,
    integralKMap_eq_suspensionKMap, suspensionKMap_comp_apply, suspensionKMap_comp_apply,
    suspensionKMap_comp_apply, prodQuot_assoc, ← suspensionKMap_comp_apply,
    integralMul_assoc hp hq hr h₁ h₂ h₃ h₄]

/-- **The external products are graded commutative**: under the exchange `X × Y ≅ Y × X` the
product `y · x` of `y ∈ K_G^n(Y, B)` and `x ∈ K_G^m(X, A)` corresponds to `(-1)^{mn} x · y`. -/
theorem integralKMul_comm (h' : n + m = k) (x : integralK m P) (y : integralK n Q) :
    integralKMap k (pairProdSwap P Q) (integralKMul h' hQ hP y x) =
      ((m * n).negOnePow : ℤ) • integralKMul h hP hQ x y := by
  rw [integralKMul_apply, integralKMul_apply, integralKMap_eq_suspensionKMap,
    suspensionKMap_comp_apply, prodQuot_swap, ← suspensionKMap_comp_apply,
    integralMul_comm h _ _ h', map_zsmul]

omit [TopologicalSpace G] in
/-- The periodicity isomorphisms are natural for pointed maps. -/
theorem integralPointedBott_natural {X Y : PointedGSpace.{u} G} (hX : IsCompactT2 X)
    (hY : IsCompactT2 Y) (f : X ⟶ Y) (m : ℤ) (y : suspensionK (m + 2).natAbs Y) :
    integralPointedBott hX m (suspensionKMap (m + 2).natAbs f y) =
      suspensionKMap m.natAbs f (integralPointedBott hY m y) := by
  refine periodicIncl_injective hX _ ?_
  rw [periodicIncl_integralPointedBott, ← periodicKMap_periodicIncl hX hY,
    ← periodicKMap_periodicIncl hX hY, periodicIncl_integralPointedBott]

/-- **Periodicity in the first factor**: `β(x) · y = β(x · y)`. -/
theorem integralKBott_integralKMul_left (h' : m + 2 + n = k + 2) (x : integralK (m + 2) P)
    (y : integralK n Q) :
    integralKMul h hP hQ (integralKBott P hP m x) y =
      integralKBott (pairProd P Q) (isClosed_pairProd hP hQ) k (integralKMul h' hP hQ x y) := by
  rw [integralKBott_eq_integralPointedBott, integralKBott_eq_integralPointedBott,
    integralKMul_apply, integralKMul_apply,
    integralPointedBott_natural _ ((isCompactT2_quotSpace P hP).smash (isCompactT2_quotSpace Q hQ)),
    integralPointedBott_integralMul_left]

/-- **Periodicity in the second factor**: `x · β(y) = β(x · y)`. -/
theorem integralKBott_integralKMul_right (h' : m + (n + 2) = k + 2) (x : integralK m P)
    (y : integralK (n + 2) Q) :
    integralKMul h hP hQ x (integralKBott Q hQ n y) =
      integralKBott (pairProd P Q) (isClosed_pairProd hP hQ) k (integralKMul h' hP hQ x y) := by
  rw [integralKBott_eq_integralPointedBott, integralKBott_eq_integralPointedBott,
    integralKMul_apply, integralKMul_apply,
    integralPointedBott_natural _ ((isCompactT2_quotSpace P hP).smash (isCompactT2_quotSpace Q hQ)),
    integralPointedBott_integralMul_right]

end Definition

/-! ### Products and the connecting homomorphisms of the exact sequences -/

section Boundary

omit [TopologicalSpace G] in
/-- The connecting homomorphisms of the periodic sums are natural. -/
theorem periodicBoundary_natural {A Y Q A' Y' Q' : PointedGSpace.{u} G} {j : A ⟶ Y}
    {c : Y ⟶ Q} {j' : A' ⟶ Y'} {c' : Y' ⟶ Q'} (hY : IsCompactT2 Y) (hA : IsCompactT2 A)
    (hQ : IsCompactT2 Q) (hj : IsClosedEmbedding (map j).1)
    (hc : IsCollapse (map c).1 (range (map j).1) Q.pt) (hY' : IsCompactT2 Y')
    (hA' : IsCompactT2 A') (hQ' : IsCompactT2 Q') (hj' : IsClosedEmbedding (map j').1)
    (hc' : IsCollapse (map c').1 (range (map j').1) Q'.pt) (α : A ⟶ A') (β : Y ⟶ Y') (γ : Q ⟶ Q')
    (h : α ≫ j' = j ≫ β) (h' : β ≫ c' = c ≫ γ) (z : PeriodicK A') :
    periodicBoundary hA hY hQ hj hc (periodicKMap α z) =
      periodicKMap γ (periodicBoundary hA' hY' hQ' hj' hc' z) :=
  Prod.ext (pointedBoundary_natural 0 hA hY hQ hj hc hA' hY' hQ' hj' hc' α β γ h h' z.2)
    ((congrArg _ (EquivariantStable.pointedBott_natural 0 hA hA' α z.1)).trans
      (pointedBoundary_natural 1 hA hY hQ hj hc hA' hY' hQ' hj' hc' α β γ h h' _))

omit [TopologicalSpace G] in
/-- The connecting homomorphisms in integral degrees are natural. -/
theorem integralPointedBoundary_natural {A Y Q A' Y' Q' : PointedGSpace.{u} G} {j : A ⟶ Y}
    {c : Y ⟶ Q} {j' : A' ⟶ Y'} {c' : Y' ⟶ Q'} (hY : IsCompactT2 Y) (hA : IsCompactT2 A)
    (hQ : IsCompactT2 Q) (hj : IsClosedEmbedding (map j).1)
    (hc : IsCollapse (map c).1 (range (map j).1) Q.pt) (hY' : IsCompactT2 Y')
    (hA' : IsCompactT2 A') (hQ' : IsCompactT2 Q') (hj' : IsClosedEmbedding (map j').1)
    (hc' : IsCollapse (map c').1 (range (map j').1) Q'.pt) (α : A ⟶ A') (β : Y ⟶ Y') (γ : Q ⟶ Q')
    (h : α ≫ j' = j ≫ β) (h' : β ≫ c' = c ≫ γ) (m : ℤ) (z : suspensionK m.natAbs A') :
    integralPointedBoundary hY hA hQ hj hc m (suspensionKMap m.natAbs α z) =
      suspensionKMap (m + 1).natAbs γ (integralPointedBoundary hY' hA' hQ' hj' hc' m z) := by
  refine periodicIncl_injective hQ _ ?_
  rw [periodicIncl_integralPointedBoundary, ← periodicKMap_periodicIncl hA hA',
    ← periodicKMap_periodicIncl hQ hQ', periodicIncl_integralPointedBoundary,
    periodicBoundary_natural hY hA hQ hj hc hY' hA' hQ' hj' hc' α β γ h h']

variable {m n k : ℤ} (h : m + n = k) (P : GTopPair G) [CompactSpace P.carrier]
  [T2Space P.carrier] (hP : IsClosed (P.sub : Set P.carrier)) (Y : Type u) [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] [CompactSpace Y] [T2Space Y]

omit [Finite G] [CompactSpace P.carrier] [T2Space P.carrier] [CompactSpace Y] [T2Space Y] in
/-- The identification of the subspace of `Y × (X, A)` with `Y × A`. -/
def subProdRight : (ofSpace (pairProd (ofSpace Y : GTopPair G) P).sub : GTopPair G) ⟶
    pairProd (ofSpace Y) (ofSpace P.sub) where
  toMap := ⟨⟨fun p ↦ (p.1.1, ⟨p.1.2, p.2.resolve_left fun h ↦ h⟩),
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)⟩, fun _ _ ↦ rfl⟩
  mapsTo _ h := h.elim

omit [Finite G] [CompactSpace P.carrier] [T2Space P.carrier] [CompactSpace Y] [T2Space Y] in
/-- The identification of the subspace of `(X, A) × Y` with `A × Y`. -/
def subProdLeft : (ofSpace (pairProd P (ofSpace Y : GTopPair G)).sub : GTopPair G) ⟶
    pairProd (ofSpace P.sub) (ofSpace Y) where
  toMap := ⟨⟨fun p ↦ (⟨p.1.1, p.2.resolve_right fun h ↦ h⟩, p.1.2),
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)⟩, fun _ _ ↦ rfl⟩
  mapsTo _ h := h.elim

omit [Finite G] [CompactSpace P.carrier] [T2Space P.carrier] [CompactSpace Y] [T2Space Y] in
/-- The map `(Y × X, ∅) → (Y, ∅) × (X, ∅)`, the identity on the spaces. -/
def spaceProd (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] :
    (ofSpace (Y × X) : GTopPair G) ⟶ pairProd (ofSpace Y) (ofSpace X) where
  toMap := .id G _
  mapsTo _ h := h.elim

/-- **The connecting homomorphism and external products, second factor**: `δ(y · a) = y · δ(a)` in
`K_G^{m+n+1}(Y × (X, A))` for `y ∈ K_G^m(Y)`, `a ∈ K_G^n(A)`. -/
theorem integralKBoundary_integralKMul_right [CompactSpace P.sub] (h' : m + (n + 1) = k + 1)
    (y : integralK m (ofSpace Y : GTopPair G)) (a : integralK n (ofSpace P.sub : GTopPair G)) :
    integralKBoundary (pairProd (ofSpace Y) P) (isClosed_pairProd isClosed_empty hP) k
        (integralKMap k (subProdRight P Y) (integralKMul h isClosed_empty isClosed_empty y a)) =
      integralKMul h' isClosed_empty hP y (integralKBoundary P hP n a) := by
  have hpr := isClosed_pairProd (P := (ofSpace Y : GTopPair G)) isClosed_empty hP
  have : CompactSpace (pairProd (ofSpace Y : GTopPair G) P).sub :=
    isCompact_iff_compactSpace.1 hpr.isCompact
  have hS := isCompactT2_quotSpace_ofSpace (G := G) (pairProd (ofSpace Y : GTopPair G) P).sub
  have hA := isCompactT2_quotSpace_ofSpace (G := G) P.sub
  have hX := isCompactT2_quotSpace_ofSpace (G := G) P.carrier
  have hY := isCompactT2_quotSpace_ofSpace (G := G) Y
  have hQ := isCompactT2_quotSpace P hP
  have hj := isClosedEmbedding_fromSub P hP
  have hc := isCollapse_toPair P hP
  have hs1 : (quotSpaceMap (subProdRight P Y) ≫ prodQuot (ofSpace Y) (ofSpace P.sub)) ≫
      smashHom (𝟙 _) (quotSpaceMap P.fromSub) = quotSpaceMap (pairProd (ofSpace Y) P).fromSub ≫
        quotSpaceMap (spaceProd Y P.carrier) ≫ prodQuot (ofSpace Y) (ofSpace P.carrier) :=
    quotSpace_hom_ext fun _ ↦ rfl
  have hs2 : (quotSpaceMap (spaceProd Y P.carrier) ≫ prodQuot (ofSpace Y) (ofSpace P.carrier)) ≫
      smashHom (𝟙 _) (quotSpaceMap P.toPair) = quotSpaceMap (pairProd (ofSpace Y) P).toPair ≫
        prodQuot (ofSpace Y) P := quotSpace_hom_ext fun _ ↦ rfl
  have e := integralPointedBoundary_natural
    (isCompactT2_quotSpace_ofSpace (pairProd (ofSpace Y : GTopPair G) P).carrier) hS
    (isCompactT2_quotSpace _ hpr) (isClosedEmbedding_fromSub _ hpr) (isCollapse_toPair _ hpr)
    (hY.smash hX) (hY.smash hA) (hY.smash hQ) (isClosedEmbedding_smash _ hY hA hX hj)
    (isCollapse_smash _ hY hX hQ hc) _ _ _ hs1 hs2 k (integralMul h hY hA y a)
  have r1 := suspensionKMap_comp_apply k.natAbs (quotSpaceMap (subProdRight P Y))
    (prodQuot (ofSpace Y) (ofSpace P.sub))
    (integralMul h hY hA y a)
  refine (congrArg (integralKBoundary _ hpr k) r1).trans ?_
  refine (LinearMap.congr_fun (integralKBoundary_eq_integralPointedBoundary _ hpr hS k) _).trans
    (e.trans ?_)
  refine congrArg (suspensionKMap (k + 1).natAbs (prodQuot (ofSpace Y) P)) ?_
  exact (integralPointedBoundary_integralMul_right h hY hX hA hQ hj hc h' y a).trans
    (congrArg (integralMul h' hY hQ y) (LinearMap.congr_fun
      (integralKBoundary_eq_integralPointedBoundary P hP hA n) a).symm)

/-- **The connecting homomorphism and external products, first factor**:
`δ(a · y) = (-1)ⁿ δ(a) · y` in `K_G^{m+n+1}((X, A) × Y)` for `a ∈ K_G^m(A)`, `y ∈ K_G^n(Y)`. -/
theorem integralKBoundary_integralKMul_left [CompactSpace P.sub] (h' : m + 1 + n = k + 1)
    (a : integralK m (ofSpace P.sub : GTopPair G)) (y : integralK n (ofSpace Y : GTopPair G)) :
    integralKBoundary (pairProd P (ofSpace Y)) (isClosed_pairProd hP isClosed_empty) k
        (integralKMap k (subProdLeft P Y) (integralKMul h isClosed_empty isClosed_empty a y)) =
      (n.negOnePow : ℤ) •
        integralKMul h' hP isClosed_empty (integralKBoundary P hP m a) y := by
  have hpr := isClosed_pairProd (Q := (ofSpace Y : GTopPair G)) hP isClosed_empty
  have : CompactSpace (pairProd P (ofSpace Y : GTopPair G)).sub :=
    isCompact_iff_compactSpace.1 hpr.isCompact
  have hS := isCompactT2_quotSpace_ofSpace (G := G) (pairProd P (ofSpace Y : GTopPair G)).sub
  have hA := isCompactT2_quotSpace_ofSpace (G := G) P.sub
  have hX := isCompactT2_quotSpace_ofSpace (G := G) P.carrier
  have hY := isCompactT2_quotSpace_ofSpace (G := G) Y
  have hQ := isCompactT2_quotSpace P hP
  have hj := isClosedEmbedding_fromSub P hP
  have hc := isCollapse_toPair P hP
  have hs1 : (quotSpaceMap (subProdLeft P Y) ≫ prodQuot (ofSpace P.sub) (ofSpace Y)) ≫
      smashHom (quotSpaceMap P.fromSub) (𝟙 _) = quotSpaceMap (pairProd P (ofSpace Y)).fromSub ≫
        quotSpaceMap (spaceProd P.carrier Y) ≫ prodQuot (ofSpace P.carrier) (ofSpace Y) :=
    quotSpace_hom_ext fun _ ↦ rfl
  have hs2 : (quotSpaceMap (spaceProd P.carrier Y) ≫ prodQuot (ofSpace P.carrier) (ofSpace Y)) ≫
      smashHom (quotSpaceMap P.toPair) (𝟙 _) = quotSpaceMap (pairProd P (ofSpace Y)).toPair ≫
        prodQuot P (ofSpace Y) := quotSpace_hom_ext fun _ ↦ rfl
  have e := integralPointedBoundary_natural
    (isCompactT2_quotSpace_ofSpace (pairProd P (ofSpace Y : GTopPair G)).carrier) hS
    (isCompactT2_quotSpace _ hpr) (isClosedEmbedding_fromSub _ hpr) (isCollapse_toPair _ hpr)
    (hX.smash hY) (hA.smash hY) (hQ.smash hY) (isClosedEmbedding_smash_right _ hY hA hX hj)
    (isCollapse_smash_right _ hY hX hQ hc) _ _ _ hs1 hs2 k (integralMul h hA hY a y)
  have r1 := suspensionKMap_comp_apply k.natAbs (quotSpaceMap (subProdLeft P Y))
    (prodQuot (ofSpace P.sub) (ofSpace Y))
    (integralMul h hA hY a y)
  refine (congrArg (integralKBoundary _ hpr k) r1).trans ?_
  refine (LinearMap.congr_fun (integralKBoundary_eq_integralPointedBoundary _ hpr hS k) _).trans
    (e.trans ?_)
  refine Eq.trans ?_ (map_zsmul (suspensionKMap (k + 1).natAbs (prodQuot P (ofSpace Y))) _ _)
  refine congrArg (suspensionKMap (k + 1).natAbs (prodQuot P (ofSpace Y))) ?_
  exact (integralPointedBoundary_integralMul_left h hY hX hA hQ hj hc h' a y).trans
    (congrArg (fun w ↦ (n.negOnePow : ℤ) • integralMul h' hQ hY w y) (LinearMap.congr_fun
      (integralKBoundary_eq_integralPointedBoundary P hP hA m) a).symm)

end Boundary

end Products

end TopComb
