module

public import TopComb.CechBorel.Module
public import TopComb.CechBorel.Sequence

@[expose] public section

/-!
# The connecting maps and the product

The connecting maps of a triple and of a short exact sequence of coefficients commute with the
product with an absolute class `a` of degree `p`, up to the sign `(−1)ᵖ`:
`δ(a ∪ x) = (−1)ᵖ a ∪ δx`. In particular they are linear over `H^*(BG; R)`
(`CechBorel.connecting_act`, `CechBorel.coeffConnecting_act`), so the exact sequences of a pair and
of coefficients are sequences of `H^*(BG; R)`-modules, up to this sign.
-/

noncomputable section

open CategoryTheory Finset TopComb.Smith TopComb.Cech TopComb.Cech.GCovering
open scoped Pointwise

namespace TopComb.CechBorel

universe u v

section Triple

variable {W : Type u} {G : Type} [Group G] [MulAction G W] {R : Type v} [CommRing R]
  {M₁ M₂ M₃ : ModuleCat.{max u v} R} {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂}
  {ρ₃ : Representation R G M₃} {K L N L₀ : PreAbstractSimplicialComplex W}

/-- **Lifts for the connecting map of a triple**: a cocycle `c` of `(L, N)` is the restriction of a
cochain `b` of `(K, N)`, and `δb` is a cocycle `e` of `(K, L)`. -/
theorem exists_triple_lift (hLK : L ≤ K) (hNL : N ≤ L)
    (hinv : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans L w → Spans L (g • w)) {n : ℕ}
    (c : cocycles L N ρ₂ n) : ∃ (b : cochains K N ρ₂ n) (e : cocycles K L ρ₂ (n + 1)),
      (∀ w : Tuple L n, b.1 ⟨w.1, w.2.mono hLK⟩ = c.1.1 w) ∧
        ∀ w, e.1.1 w = (coboundary K N ρ₂ n b).1 w := by
  have hS := (tripleShortExact ρ₂ hLK hNL hinv).map_of_exact
    (HomologicalComplex.eval (ModuleCat.{max u v} R) _ n)
  obtain ⟨b, hb⟩ := hS.moduleCat_surjective_g c.1
  let b' : cochains K N ρ₂ n := b
  have hb' : ∀ w : Tuple L n, b'.1 ⟨w.1, w.2.mono hLK⟩ = c.1.1 w := fun w =>
    congrFun (congrArg Subtype.val hb) w
  have hz : ∀ w : Tuple K (n + 1), Spans L w.1 → (coboundary K N ρ₂ n b').1 w = 0 := fun w hw => by
    have h := congrFun (congrArg Subtype.val (mem_cocycles.1 c.2)) (⟨w.1, hw⟩ : Tuple L (n + 1))
    refine Eq.trans ?_ h
    rw [coboundary_apply, coboundary_apply]
    exact Finset.sum_congr rfl fun j _ => congrArg _ (hb' (Tuple.comp ⟨w.1, hw⟩ _))
  let e : cochains K L ρ₂ (n + 1) := ⟨(coboundary K N ρ₂ n b').1, (coboundary K N ρ₂ n b').2.1, hz⟩
  refine ⟨b', ⟨e, ?_⟩, hb', fun _ => rfl⟩
  rw [mem_cocycles]
  have h := coboundary_coboundary b'
  exact Subtype.ext (funext fun w => congrFun (congrArg Subtype.val h) w)

/-- **The connecting map of a triple and the product**: `δ(a|_L ∪ y) = (−1)ᵖ a ∪ δy` for a class
`a` of `K` of degree `p`. -/
theorem tripleConnecting_cup (μ : CoeffPairing ρ₁ ρ₂ ρ₃) (hN : CupSpans L₀ N N)
    (hL : CupSpans L₀ L L) (hLK : L ≤ K) (hNL : N ≤ L)
    (hinv : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans L w → Spans L (g • w)) {p q n : ℕ}
    (h : p + q = n) (h' : p + (q + 1) = n + 1) (x : tupleCohomology K L₀ ρ₁ p)
    (y : tupleCohomology L N ρ₂ q) :
    (tripleConnecting ρ₃ hLK hNL hinv n).hom
        (tupleCohomologyCup μ hN h ((restrictCohomology ρ₁ hLK (le_refl L₀) p).hom x) y) =
      (-1 : R) ^ p • tupleCohomologyCup μ hL h' x ((tripleConnecting ρ₂ hLK hNL hinv q).hom y) := by
  obtain ⟨a, rfl⟩ := exists_cocycleClass x
  obtain ⟨c, rfl⟩ := exists_cocycleClass y
  obtain ⟨b, e, hb, he⟩ := exists_triple_lift hLK hNL hinv c
  rw [tripleConnecting_cocycleClass hLK hNL hinv c b hb e he]
  have hr : (restrictCohomology ρ₁ hLK (le_refl L₀) p).hom (cocycleClass K L₀ ρ₁ p a) =
      cocycleClass L L₀ ρ₁ p (cocyclesMap (MonoidHom.id G) id (fun _ _ => rfl)
        (Carries.id_of_le hLK) (Carries.id_of_le (le_refl L₀)) LinearMap.id (fun _ _ => rfl) p a) :=
    tupleCohomologyMap_cocycleClass _ _ _ _ _ _ _ p a
  rw [hr, tupleCohomologyCup_cocycleClass, tupleCohomologyCup_cocycleClass, ← map_smul]
  refine tripleConnecting_cocycleClass hLK hNL hinv _ (cupCochain μ hN h a.1 b) (fun w => ?_) _
    fun w => ?_
  · exact congrArg (μ.toLinearMap (a.1.1 ⟨_, _⟩)) (hb (w.comp (backPos h)))
  · rw [coboundary_cupCochain, mem_cocycles.1 a.2, map_zero, LinearMap.zero_apply, zero_add]
    exact congrArg (fun m => (-1 : R) ^ p • μ.toLinearMap (a.1.1 (w.comp (frontPos h'))) m)
      (he (w.comp (backPos h')))

end Triple

section Coefficients

variable {W : Type u} {G : Type} [Group G] [MulAction G W] {R : Type v} [CommRing R]
  {M M₁ M₂ M₃ M₁' M₂' M₃' : ModuleCat.{max u v} R} {ρ : Representation R G M}
  {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂} {ρ₃ : Representation R G M₃}
  {ρ₁' : Representation R G M₁'} {ρ₂' : Representation R G M₂'} {ρ₃' : Representation R G M₃'}
  {K L L₀ : PreAbstractSimplicialComplex W}
  (i : M₁ →ₗ[R] M₂) (hi : ∀ (g : G) m, i (ρ₁ g m) = ρ₂ g (i m))
  (q : M₂ →ₗ[R] M₃) (hq : ∀ (g : G) m, q (ρ₂ g m) = ρ₃ g (q m))
  (i' : M₁' →ₗ[R] M₂') (hi' : ∀ (g : G) m, i' (ρ₁' g m) = ρ₂' g (i' m))
  (q' : M₂' →ₗ[R] M₃') (hq' : ∀ (g : G) m, q' (ρ₂' g m) = ρ₃' g (q' m))
  (hinj : Function.Injective i) (hexact : Function.Exact i q) (hsurj : Function.Surjective q)
  (hinj' : Function.Injective i') (hexact' : Function.Exact i' q')
  (hsurj' : Function.Surjective q')
  (hK : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans K w → Spans K (g • w))
  (hL : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans L w → Spans L (g • w))
  (hfree : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans K w → ¬ Spans L w → g • w = w → g = 1)

include hi hq hinj hexact hsurj hK hL hfree in
/-- **Lifts for the connecting map of coefficients**: a cocycle `c` with values in `M₃` is `q ∘ b`
for a cochain `b`, and `δb = i ∘ e` for a cocycle `e`. -/
theorem exists_coeff_lift {n : ℕ} (c : cocycles K L ρ₃ n) :
    ∃ (b : cochains K L ρ₂ n) (e : cocycles K L ρ₁ (n + 1)), (∀ w, q (b.1 w) = c.1.1 w) ∧
      ∀ w, i (e.1.1 w) = (coboundary K L ρ₂ n b).1 w := by
  have hS := coeffShortExact i hi q hq hinj hexact hsurj hK hL hfree
  obtain ⟨b, hb⟩ := (hS.map_of_exact
    (HomologicalComplex.eval (ModuleCat.{max u v} R) _ n)).moduleCat_surjective_g c.1
  let b' : cochains K L ρ₂ n := b
  have hb' : ∀ w : Tuple K n, q (b'.1 w) = c.1.1 w := fun w =>
    congrFun (congrArg Subtype.val hb) w
  have hz : ∀ w, q ((coboundary K L ρ₂ n b').1 w) = 0 := fun w => by
    refine Eq.trans ?_ (congrFun (congrArg Subtype.val (mem_cocycles.1 c.2)) w)
    rw [coboundary_apply, coboundary_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => (map_smul q _ _).trans (congrArg _ (hb' _))
  choose e he using fun w => (hexact _).1 (hz w)
  let e' : cochains K L ρ₁ (n + 1) := ⟨e, fun g x y h => hinj (by
    rw [he, hi, he, cochains_smul _ g h]), fun x hx => hinj (by
    rw [he, map_zero, cochains_eq_zero _ hx])⟩
  refine ⟨b', ⟨e', ?_⟩, hb', he⟩
  rw [mem_cocycles]
  refine Subtype.ext (funext fun w => hinj ?_)
  have h := coboundary_coboundary b'
  refine Eq.trans ?_ ((congrFun (congrArg Subtype.val h) w).trans (map_zero i).symm)
  rw [coboundary_apply, coboundary_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => (map_smul i _ _).trans (congrArg _ (he _))

/-- **The connecting map of coefficients and the product**: `δ(a ∪ y) = (−1)ᵖ a ∪ δy`, for
pairings `μⱼ` with the terms of two exact sequences that commute with the maps of the sequences. -/
theorem coeffConnecting_cup (μ₁ : CoeffPairing ρ ρ₁ ρ₁') (μ₂ : CoeffPairing ρ ρ₂ ρ₂')
    (μ₃ : CoeffPairing ρ ρ₃ ρ₃')
    (h₁₂ : ∀ a m, i' (μ₁.toLinearMap a m) = μ₂.toLinearMap a (i m))
    (h₂₃ : ∀ a m, q' (μ₂.toLinearMap a m) = μ₃.toLinearMap a (q m)) (hL₀ : CupSpans L₀ L L)
    {p r n : ℕ} (h : p + r = n) (h' : p + (r + 1) = n + 1) (x : tupleCohomology K L₀ ρ p)
    (y : tupleCohomology K L ρ₃ r) :
    (coeffConnecting i' hi' q' hq' hinj' hexact' hsurj' hK hL hfree n).hom
        (tupleCohomologyCup μ₃ hL₀ h x y) =
      (-1 : R) ^ p • tupleCohomologyCup μ₁ hL₀ h' x
        ((coeffConnecting i hi q hq hinj hexact hsurj hK hL hfree r).hom y) := by
  obtain ⟨a, rfl⟩ := exists_cocycleClass x
  obtain ⟨c, rfl⟩ := exists_cocycleClass y
  obtain ⟨b, e, hb, he⟩ := exists_coeff_lift i hi q hq hinj hexact hsurj hK hL hfree c
  rw [coeffConnecting_cocycleClass i hi q hq hinj hexact hsurj hK hL hfree c b hb e he,
    tupleCohomologyCup_cocycleClass, tupleCohomologyCup_cocycleClass, ← map_smul]
  refine coeffConnecting_cocycleClass i' hi' q' hq' hinj' hexact' hsurj' hK hL hfree _
    (cupCochain μ₂ hL₀ h a.1 b) (fun w => ?_) _ fun w => ?_
  · exact (h₂₃ _ _).trans (congrArg _ (hb _))
  · rw [coboundary_cupCochain, mem_cocycles.1 a.2, map_zero, LinearMap.zero_apply, zero_add]
    refine (map_smul i' _ _).trans (congrArg ((-1 : R) ^ p • ·) ((h₁₂ _ _).trans ?_))
    exact congrArg (μ₂.toLinearMap (a.1.1 (w.comp (frontPos h')))) (he (w.comp (backPos h')))

end Coefficients

section Colimit

variable {G : Type} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]
  {R : Type v} [CommRing R] {A B C : Set X}

/-- Classes of two pairs come from a common covering. -/
theorem exists_toCohomologyIn_eq_pair {M₁ M₂ : ModuleCat.{max u v} R} {ρ₁ : Representation R G M₁}
    {ρ₂ : Representation R G M₂} {A₁ B₁ A₂ B₂ : Set X} {p q : ℕ} (x : cohomologyIn A₁ B₁ ρ₁ p)
    (y : cohomologyIn A₂ B₂ ρ₂ q) :
    ∃ (𝒰 : GCovering G X) (x' : nerveCohomology 𝒰 A₁ B₁ ρ₁ p)
      (y' : nerveCohomology 𝒰 A₂ B₂ ρ₂ q), (toCohomologyIn A₁ B₁ ρ₁ p 𝒰).hom x' = x ∧
        (toCohomologyIn A₂ B₂ ρ₂ q 𝒰).hom y' = y := by
  obtain ⟨𝒰, x₀, rfl⟩ := exists_toCohomologyIn_eq x
  obtain ⟨𝒱, y₀, rfl⟩ := exists_toCohomologyIn_eq y
  obtain ⟨x', hx⟩ := exists_toCohomologyIn_eq_of_refines (inf_refines_left 𝒰 𝒱) x₀
  obtain ⟨y', hy⟩ := exists_toCohomologyIn_eq_of_refines (inf_refines_right 𝒰 𝒱) y₀
  exact ⟨_, x', y', hx, hy⟩

/-- **The connecting map of a triple and the product**: `δ(a|_B ∪ y) = (−1)ᵖ a ∪ δy` for
`a ∈ Ȟᵖ_G(A; ρ₁)` and `y ∈ Ȟ^q_G(B, C; ρ₂)`. -/
theorem connecting_cup {M₁ M₂ M₃ : ModuleCat.{max u v} R} {ρ₁ : Representation R G M₁}
    {ρ₂ : Representation R G M₂} {ρ₃ : Representation R G M₃} (μ : CoeffPairing ρ₁ ρ₂ ρ₃)
    (hBA : B ⊆ A) (hCB : C ⊆ B) (hB : ∀ g : G, g • B ⊆ B) {p q n : ℕ} (h : p + q = n)
    (h' : p + (q + 1) = n + 1) (a : cohomologyIn A ∅ ρ₁ p) (y : cohomologyIn B C ρ₂ q) :
    (cohomologyInConnecting ρ₃ hBA hCB hB n).hom (cup μ B Set.subset_union_right h
        ((cohomologyInRestrict ρ₁ p hBA (subset_refl ∅)).hom a) y) =
      (-1 : R) ^ p • cup μ A Set.subset_union_right h' a
        ((cohomologyInConnecting ρ₂ hBA hCB hB q).hom y) := by
  obtain ⟨𝒰, a, y, rfl, rfl⟩ := exists_toCohomologyIn_eq_pair a y
  have e₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toCohomologyIn_restrict (ρ := ρ₁) (n := p) hBA (subset_refl ∅) 𝒰)) a
  have e₂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toCohomologyIn_connecting (ρ := ρ₂) (n := q) hBA hCB hB 𝒰)) y
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
    at e₁ e₂
  rw [e₁, e₂, cup_toCohomologyIn, cup_toCohomologyIn, ← map_smul]
  have e₃ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toCohomologyIn_connecting (ρ := ρ₃) (n := n) hBA hCB hB 𝒰))
    (nerveCup μ 𝒰 B Set.subset_union_right h ((restrictCohomology ρ₁ (borelNerve_mono 𝒰 hBA)
      (borelNerve_mono 𝒰 (subset_refl ∅)) p).hom a) y)
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply] at e₃
  refine e₃.trans (congrArg (toCohomologyIn A B ρ₃ (n + 1) 𝒰).hom ?_)
  exact tripleConnecting_cup μ (cupSpans_borelNerve 𝒰 Set.subset_union_right)
    (cupSpans_borelNerve 𝒰 Set.subset_union_right) (borelNerve_mono 𝒰 hBA)
    (borelNerve_mono 𝒰 hCB) (fun g _ _ => spans_borelNerve_smul hB g) h h' a y

/-- **The connecting map of coefficients and the product**: `δ(a ∪ y) = (−1)ᵖ a ∪ δy` for
`a ∈ Ȟᵖ_G(A; ρ)`, and pairings with the terms of two exact sequences of coefficients that commute
with the maps of the sequences. -/
theorem coeffCohomologyConnecting_cup {M M₁ M₂ M₃ M₁' M₂' M₃' : ModuleCat.{max u v} R}
    {ρ : Representation R G M} {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂}
    {ρ₃ : Representation R G M₃} {ρ₁' : Representation R G M₁'} {ρ₂' : Representation R G M₂'}
    {ρ₃' : Representation R G M₃'} {i : CoeffHom (MonoidHom.id G) ρ₁ ρ₂}
    {q : CoeffHom (MonoidHom.id G) ρ₂ ρ₃} {i' : CoeffHom (MonoidHom.id G) ρ₁' ρ₂'}
    {q' : CoeffHom (MonoidHom.id G) ρ₂' ρ₃'} (e : CoeffExact i q) (e' : CoeffExact i' q')
    (μ₁ : CoeffPairing ρ ρ₁ ρ₁') (μ₂ : CoeffPairing ρ ρ₂ ρ₂') (μ₃ : CoeffPairing ρ ρ₃ ρ₃')
    (h₁₂ : ∀ a m, i'.toLinearMap (μ₁.toLinearMap a m) = μ₂.toLinearMap a (i.toLinearMap m))
    (h₂₃ : ∀ a m, q'.toLinearMap (μ₂.toLinearMap a m) = μ₃.toLinearMap a (q.toLinearMap m))
    (hA : ∀ g : G, g • A ⊆ A) (hB : ∀ g : G, g • B ⊆ B) {p r n : ℕ} (h : p + r = n)
    (h' : p + (r + 1) = n + 1) (a : cohomologyIn A ∅ ρ p) (y : cohomologyIn A B ρ₃ r) :
    (coeffCohomologyConnecting A B e' hA hB n).hom (cup μ₃ A Set.subset_union_right h a y) =
      (-1 : R) ^ p • cup μ₁ A Set.subset_union_right h' a
        ((coeffCohomologyConnecting A B e hA hB r).hom y) := by
  obtain ⟨𝒰, a, y, rfl, rfl⟩ := exists_toCohomologyIn_eq_pair a y
  have e₂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toCohomologyIn_coeffConnecting e hA hB r 𝒰)) y
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply] at e₂
  rw [e₂, cup_toCohomologyIn, cup_toCohomologyIn, ← map_smul]
  have e₃ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toCohomologyIn_coeffConnecting e' hA hB n 𝒰)) (nerveCup μ₃ 𝒰 A Set.subset_union_right h a y)
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply] at e₃
  refine e₃.trans (congrArg (toCohomologyIn A B ρ₁' (n + 1) 𝒰).hom ?_)
  exact coeffConnecting_cup i.toLinearMap i.map_smul' q.toLinearMap q.map_smul' i'.toLinearMap
    i'.map_smul' q'.toLinearMap q'.map_smul' e.injective e.exact e.surjective e'.injective e'.exact
    e'.surjective (fun g _ _ => spans_borelNerve_smul hA g)
    (fun g _ _ => spans_borelNerve_smul hB g)
    (fun g _ w _ _ h => (borelVertex_smul_eq_iff g (w 0)).1 (congrFun h 0)) μ₁ μ₂ μ₃ h₁₂ h₂₃
    (cupSpans_borelNerve 𝒰 Set.subset_union_right) h h' a y

variable {M M₁ M₂ M₃ : ModuleCat.{max u v} R} {ρ : Representation R G M}
  {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂} {ρ₃ : Representation R G M₃}

/-- The characteristic map commutes with restriction to subsets. -/
theorem restrict_fromPoint (hBA : B ⊆ A) {p : ℕ} (a : classifyingCohomology.{u} G R p) :
    (cohomologyInRestrict _ p hBA (subset_refl ∅)).hom ((fromPoint A p).hom a) =
      (fromPoint B p).hom a := by
  rw [← cohomologyInMap_eq_restrict]
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyInMap_comp
    (α := MonoidHom.id G) (β := MonoidHom.id G) (f := (id : X → X))
    (f' := fun _ : X => PUnit.unit.{u + 1}) continuous_id (fun _ _ => rfl) continuous_const
    (fun _ _ => rfl) continuous_const (fun _ _ => rfl) hBA (Set.empty_subset _)
    (Set.subset_univ _) (Set.empty_subset _) (Set.subset_univ _) (Set.empty_subset _)
    (CoeffHom.id _) (CoeffHom.id _) p)) a).symm

/-- **The connecting map of a triple is linear over `H^*(BG; R)`** up to sign:
`δ(a · x) = (−1)ᵖ a · δx` for `a` of degree `p`. -/
theorem connecting_act (hBA : B ⊆ A) (hCB : C ⊆ B) (hB : ∀ g : G, g • B ⊆ B)
    {p q n : ℕ} (h : p + q = n) (a : classifyingCohomology.{u} G R p) (x : cohomologyIn B C ρ q) :
    (cohomologyInConnecting ρ hBA hCB hB n).hom (act B C ρ h a x) =
      (-1 : R) ^ p • act A B ρ (by omega) a ((cohomologyInConnecting ρ hBA hCB hB q).hom x) := by
  rw [act_apply, act_apply, ← restrict_fromPoint hBA]
  exact connecting_cup (scalarPairing ρ) hBA hCB hB h (by omega) _ x

/-- **The connecting map of a sequence of coefficients is linear over `H^*(BG; R)`** up to sign:
`δ(a · x) = (−1)ᵖ a · δx` for `a` of degree `p`. -/
theorem coeffConnecting_act {i : CoeffHom (MonoidHom.id G) ρ₁ ρ₂}
    {q' : CoeffHom (MonoidHom.id G) ρ₂ ρ₃} (e : CoeffExact i q') (hA : ∀ g : G, g • A ⊆ A)
    (hB : ∀ g : G, g • B ⊆ B) {p q n : ℕ} (h : p + q = n)
    (a : classifyingCohomology.{u} G R p) (x : cohomologyIn A B ρ₃ q) :
    (coeffCohomologyConnecting A B e hA hB n).hom (act A B ρ₃ h a x) =
      (-1 : R) ^ p • act A B ρ₁ (by omega) a
        ((coeffCohomologyConnecting A B e hA hB q).hom x) := by
  rw [act_apply, act_apply]
  exact coeffCohomologyConnecting_cup e e (scalarPairing ρ₁) (scalarPairing ρ₂) (scalarPairing ρ₃)
    (fun (a : fieldCoeff.{v, u} R) m => map_smul i.toLinearMap a.down m)
    (fun (a : fieldCoeff.{v, u} R) m => map_smul q'.toLinearMap a.down m) hA hB h (by omega) _ x

end Colimit

end TopComb.CechBorel
