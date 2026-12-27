module

public import TopComb.Cohomology.BorelLocalization
public import TopComb.ElementaryAbelianIndex.EquivariantValues
public import TopComb.ElementaryAbelianIndex.InducedModules
public import TopComb.ProjectiveCohomologyBorel.CoefficientReduction

/-!
# Classes that vanish on proper subgroups act nilpotently

Let `G` be a discrete group and `ξ ∈ Hˢ(BG; k)` a class whose image in `Hˢ(EG ×_G G/H; k)` is zero
for every proper subgroup `H`. Let `M` be a representation of `G`.

* If `M` is a finite direct sum of submodules permuted by `G` without a fixed summand, then
  `ξ ∪ x = 0` for all `x ∈ H^*(BG; M)`
  (`TopComb.JoinBorel.coefficientProduct_eq_zero`).
* If `M` has a filtration of length `r` with such quotients, then `ξ ∪ (ξ ∪ ⋯ ∪ (ξ ∪ x)) = 0` with
  `r` factors `ξ` (`TopComb.JoinBorel.isKilledBy_of_hasInducedFiltration`). Thus `ξ` acts
  nilpotently on `H^*(BG; M)`.

For the first statement let `a` be a cocycle of `BG` for `ξ`. For every index `i` of a summand `M_i`
the pullback of `a` to `EG` is the coboundary of a cochain `b_i`, and the `b_i` can be chosen
with `b_{g i}(g e) = b_i(e)`; for a cocycle `x` with values in `M` the cochain
`∑ b_i ⌣ x_i` is equivariant and its coboundary is `a ⌣ x`.

References: P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration
spaces*, J. Topology 8 (2015), Section 4; K. S. Brown, *Cohomology of Groups*, Section III.6.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex
  Convexity TauCeti.LocalCoefficientSystem MulAction

namespace TopComb

/-! ### Operators of positive degree -/

section Killed

variable {k : Type*} [CommRing k] {V W : ℕ → Type*} [∀ q, AddCommGroup (V q)] [∀ q, Module k (V q)]
  [∀ q, AddCommGroup (W q)] [∀ q, Module k (W q)] {s : ℕ}

/-- For an operator `m` of degree `s` on a graded module the element `x` satisfies
`m (m (⋯ (m x))) = 0`, with `d` factors `m`. -/
def IsKilledBy (m : ∀ q, V q →ₗ[k] V (s + q)) (d q : ℕ) (x : V q) : Prop :=
  match d with
  | 0 => x = 0
  | d + 1 => IsKilledBy m d (s + q) (m q x)

variable {m : ∀ q, V q →ₗ[k] V (s + q)} {m' : ∀ q, W q →ₗ[k] W (s + q)}

theorem isKilledBy_zero (d q : ℕ) : IsKilledBy m d q 0 := by
  induction d generalizing q with
  | zero => rfl
  | succ d ih =>
    change IsKilledBy m d (s + q) (m q 0)
    rw [map_zero]
    exact ih _

theorem IsKilledBy.neg {d q : ℕ} {x : V q} (h : IsKilledBy m d q x) : IsKilledBy m d q (-x) := by
  induction d generalizing q with
  | zero => exact neg_eq_zero.2 h
  | succ d ih =>
    change IsKilledBy m d (s + q) (m q (-x))
    rw [map_neg]
    exact ih h

theorem IsKilledBy.mono {d d' q : ℕ} {x : V q} (h : IsKilledBy m d q x) (hd : d ≤ d') :
    IsKilledBy m d' q x := by
  induction d generalizing q d' with
  | zero => rw [show x = 0 from h]; exact isKilledBy_zero _ _
  | succ d ih =>
    obtain ⟨d', rfl⟩ : ∃ i, d' = i + 1 := ⟨d' - 1, by omega⟩
    exact ih (q := s + q) (d' := d') h (by omega)

/-- The property is preserved by maps, of some degree `t`, that commute with the operators up to a
sign. -/
theorem IsKilledBy.map {t : ℕ} (f : ∀ q q', q + t = q' → V q →ₗ[k] W q')
    (hf : ∀ q q' (h : q + t = q') x, f (s + q) (s + q') (by omega) (m q x) = m' q' (f q q' h x) ∨
      f (s + q) (s + q') (by omega) (m q x) = -m' q' (f q q' h x)) {d q q' : ℕ} (h : q + t = q')
    {x : V q} (hx : IsKilledBy m d q x) : IsKilledBy m' d q' (f q q' h x) := by
  induction d generalizing q q' with
  | zero =>
    rw [show x = 0 from hx]
    exact map_zero _
  | succ d ih =>
    have h₁ := ih (by omega : s + q + t = s + q') hx
    change IsKilledBy m' d (s + q') (m' q' (f q q' h x))
    rcases hf q q' h x with h₂ | h₂
    · rwa [h₂] at h₁
    · rw [h₂] at h₁
      rw [← neg_neg (m' q' _)]
      exact h₁.neg

/-- If the operator is injective, only zero is killed. -/
theorem IsKilledBy.eq_zero (hm : ∀ q, Function.Injective (m q)) {d q : ℕ} {x : V q}
    (h : IsKilledBy m d q x) : x = 0 := by
  induction d generalizing q with
  | zero => exact h
  | succ d ih => exact hm q ((ih h).trans (map_zero _).symm)

end Killed

namespace JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {k : Type} [CommRing k]

local notation "kk" => ModuleCat.of k k

/-! ### The cochains of `EG` for a class that vanishes on orbits -/

section Orbit

variable {X : Type} [TopologicalSpace X] [MulAction G X]

/-- The map `EG → X_G`, `e ↦ [e, x]`, for a point `x` of `X`, on singular simplices. -/
def pointSection (x : X) : joinSimplices G ⟶ TopCat.toSSet.obj (TopCat.of (Space G X)) :=
  TopCat.toSSet.map (TopCat.ofHom ⟨fun e ↦ Quotient.mk _ (e, x),
    continuous_quotient_mk'.comp (by fun_prop)⟩)

omit [IsTopologicalGroup G] in
theorem pointSection_proj (x : X) {p : ℕ} (e : (joinSimplices G) _⦋p⦌) :
    (TopCat.toSSet.map (projHom G X)).app _ ((pointSection x).app _ e) =
      (singularQuotient G).app _ e := rfl

theorem pointSection_smul (g : G) (x : X) {p : ℕ} (e : (joinSimplices G) _⦋p⦌) :
    (pointSection (g • x)).app _ ((joinSmul g).app _ e) = (pointSection x).app _ e :=
  singularSimplex.injective (ContinuousMap.ext fun _ ↦
    Quotient.sound (s := orbitRel G (MilnorJoin G × X)) ⟨g, rfl⟩)

variable [DiscreteTopology G]

instance continuousSMul_discreteOrbit (H : Subgroup G) :
    ContinuousSMul G (DiscreteOrbit H) :=
  ⟨continuous_of_discreteTopology⟩

variable (G) in
/-- The class `ξ ∈ Hˢ(BG; k)` is mapped to zero in `Hˢ(EG ×_G G/H; k)` for every proper subgroup
`H` of `G`. -/
def VanishesOnProperOrbits {s : ℕ} (ξ : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) s) :
    Prop :=
  ∀ H : Subgroup G, H ≠ ⊤ → cohomologyMap (projHom G (DiscreteOrbit H)) s ξ = 0

omit [DiscreteTopology G] in
/-- A cocycle of degree zero whose class vanishes on an orbit is zero. -/
theorem eq_zero_of_cohomologyMap_eq_zero
    (a : normalizedCocycles (TopCat.toSSet.obj (TopCat.of (MilnorJoin.Base G))) kk 0)
    {H : Subgroup G}
    (ha : cohomologyMap (projHom G (DiscreteOrbit H)) 0 (normalizedClass _ kk 0 a) = 0) :
    a = 0 := by
  obtain ⟨h, h'⟩ := exists_cohomologyMap_normalizedClass (projHom G (DiscreteOrbit H)) a
  have h₁ := (normalizedClass_zero_eq_zero_iff _).1 (h'.symm.trans ha)
  refine Subtype.ext (funext fun σ ↦ ?_)
  obtain ⟨e, rfl⟩ := surjective_singularQuotient 0 σ
  exact congrFun (congrArg Subtype.val h₁)
    ((pointSection (X := DiscreteOrbit H) (QuotientGroup.mk 1)).app _ e)

omit [DiscreteTopology G] in
/-- **Compatible cochains.** Let `ι` be a set with an operation of `G` without a fixed point. If
the class of a cocycle `a` of `BG` vanishes on all proper orbits, there are cochains `b i` of `EG`,
`i ∈ ι`, whose coboundary is the pullback of `a`, with `b (g i) (g e) = b i e`. -/
theorem exists_compatible_cochains {ι : Type} [MulAction G ι] (hι : ∀ i : ι, ∃ g : G, g • i ≠ i)
    {s : ℕ} (a : normalizedCocycles (TopCat.toSSet.obj (TopCat.of (MilnorJoin.Base G))) kk (s + 1))
    (ha : VanishesOnProperOrbits G (normalizedClass _ kk (s + 1) a)) :
    ∃ b : ι → (joinSimplices G) _⦋s⦌ → kk,
      (∀ i, moduleCobd (joinSimplices G) kk s (b i) = a.1 ∘ (singularQuotient G).app _) ∧
        ∀ g i e, b (g • i) ((joinSmul g).app _ e) = b i e := by
  have h₁ (H : Subgroup G) (hH : H ≠ ⊤) : ∃ w : (TopCat.toSSet.obj
      (TopCat.of (Space G (DiscreteOrbit H)))) _⦋s⦌ → kk, moduleCobd _ kk s w =
        a.1 ∘ (TopCat.toSSet.map (projHom G (DiscreteOrbit H))).app _ := by
    obtain ⟨h, h'⟩ := exists_cohomologyMap_normalizedClass (projHom G (DiscreteOrbit H)) a
    obtain ⟨w, -, hw⟩ := (normalizedClass_eq_zero_iff _).1 (h'.symm.trans (ha H hH))
    exact ⟨w, hw⟩
  let r (i : ι) : ι := (Quotient.mk (orbitRel G ι) i).out
  have hr (i : ι) : ∃ g : G, g • r i = i :=
    Quotient.exact (s := orbitRel G ι) (Quotient.out_eq (Quotient.mk (orbitRel G ι) i)).symm
  choose γ hγ using hr
  have hr' (g : G) (i : ι) : r (g • i) = r i :=
    congrArg Quotient.out (Quotient.sound (s := orbitRel G ι) ⟨g, rfl⟩)
  have hstab (i : ι) : stabilizer G i ≠ ⊤ := fun h ↦ by
    obtain ⟨g, hg⟩ := hι i
    exact hg (mem_stabilizer_iff.1 (h ▸ Subgroup.mem_top g))
  choose w hw using fun i ↦ h₁ (stabilizer G i) (hstab i)
  let c (i : ι) : DiscreteOrbit (stabilizer G (r i)) := QuotientGroup.mk (γ i)
  refine ⟨fun i ↦ w (r i) ∘ (pointSection (c i)).app _, fun i ↦ ?_, fun g i e ↦ ?_⟩
  · refine (simplexCobd_comp (pointSection (c i)) (w (r i))).trans ?_
    refine (congrArg (· ∘ (pointSection (c i)).app _) (hw (r i))).trans ?_
    rfl
  · have key : ∀ (j : ι) (hj : j = r i) (g' : G), g' • j = g • i →
        w j ((pointSection (X := DiscreteOrbit (stabilizer G j)) (QuotientGroup.mk g')).app _
          ((joinSmul g).app _ e)) = w (r i) ((pointSection (c i)).app _ e) := by
      rintro _ rfl g' hg'
      have h₂ : (QuotientGroup.mk g' : DiscreteOrbit (stabilizer G (r i))) = g • c i := by
        refine (QuotientGroup.eq.2 (mem_stabilizer_iff.2 ?_)).symm
        change ((g * γ i)⁻¹ * g') • r i = r i
        rw [mul_smul, hg', inv_smul_eq_iff, mul_smul, hγ]
      rw [h₂, pointSection_smul]
    exact key _ (hr' g i) _ (hγ (g • i))

end Orbit

/-! ### The product with a class that vanishes on proper orbits -/

section Product

variable [DiscreteTopology G] {M : Type} [AddCommGroup M] [Module k M]
  (ρ : Representation k (G ⧸ Subgroup.pathComponentOne G) M)

/-- For compatible cochains `b i` and a cocycle `x` with values in a sum of permuted summands the
cochain `∑ b i ⌣ x_i` is equivariant and its coboundary is `a ⌣ x`. -/
theorem exists_d_eq_localCup {ι : Type} [Fintype ι]
    [MulAction (G ⧸ Subgroup.pathComponentOne G) ι] (P : PermutedProjections ρ ι) {s q : ℕ}
    (a : normalizedCocycles (TopCat.toSSet.obj (TopCat.of (MilnorJoin.Base G))) kk (s + 1))
    (b : ι → (joinSimplices G) _⦋s⦌ → kk)
    (hb : ∀ i, moduleCobd (joinSimplices G) kk s (b i) = a.1 ∘ (singularQuotient G).app _)
    (hb' : ∀ (g : G) i e, b ((QuotientGroup.mk g : G ⧸ Subgroup.pathComponentOne G) • i)
      ((joinSmul g).app _ e) = b i e)
    (x : (cochainComplex (componentSystem ρ)).X q)
    (hx : (cochainComplex (componentSystem ρ)).d q (q + 1) x = 0) :
    ∃ w : (cochainComplex (componentSystem ρ)).X (s + q),
      (cochainComplex (componentSystem ρ)).d (s + q) (s + q + 1) w =
        localCup (L₁ := (constantFunctor (TopCat.of (MilnorJoin.Base G))).obj kk)
          (λ_ (componentSystem ρ)).hom (by omega : s + 1 + q = s + q + 1)
            (constantCocycle _ a).1 x := by
  let β : kk →ₗ[k] ModuleCat.of k M →ₗ[k] ModuleCat.of k M := LinearMap.lsmul k M
  let y (i : ι) : (joinSimplices G) _⦋q⦌ → ModuleCat.of k M := fun e ↦ P.proj i (liftValue ρ e x)
  have hy (i : ι) : moduleCobd (joinSimplices G) (ModuleCat.of k M) q (y i) = 0 := by
    refine (moduleCobd_comp (M := ModuleCat.of k M) (N := ModuleCat.of k M)
      (ModuleCat.ofHom (P.proj i)) fun e ↦ liftValue ρ e x).trans (funext fun e ↦ ?_)
    rw [Function.comp_apply, ← liftValue_d, hx, map_zero]
    exact map_zero (P.proj i)
  let f : (joinSimplices G) _⦋s + q⦌ → ModuleCat.of k M :=
    ∑ i, bilinearProduct β rfl (b i) (y i)
  have hf (e) : f e = ∑ i, bilinearProduct β rfl (b i) (y i) e := Finset.sum_apply _ _ _
  obtain ⟨w, hw⟩ := exists_liftValue ρ (p := s + q) f fun g e ↦ by
    rw [hf, hf, map_sum, ← Equiv.sum_comp (MulAction.toPerm (QuotientGroup.mk g :
      G ⧸ Subgroup.pathComponentOne G))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (show k from b ((QuotientGroup.mk g : G ⧸ Subgroup.pathComponentOne G) • i)
        (simplexFront s _ ((joinSmul g).app _ e))) •
      P.proj ((QuotientGroup.mk g : G ⧸ Subgroup.pathComponentOne G) • i)
        (liftValue ρ (simplexBack s q _ ((joinSmul g).app _ e)) x) =
        ρ _ ((show k from b i (simplexFront s _ e)) •
          P.proj i (liftValue ρ (simplexBack s q _ e) x))
    have h₁ : simplexBack s q (by omega) ((joinSmul g).app _ e) =
        (joinSmul g).app _ (simplexBack s q (by omega) e) :=
      (NatTrans.naturality_apply (joinSmul g) _ e).symm
    rw [simplexFront_app, hb', h₁, liftValue_joinSmul, P.proj_smul, map_smul]
  refine ⟨w, liftValue_ext ρ fun e ↦ ?_⟩
  rw [liftValue_d, liftValue_localCup]
  have h₁ : (fun e ↦ liftValue ρ e w) = f := funext hw
  rw [h₁, map_sum, Finset.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) ((Finset.smul_sum (N := M)).symm.trans
    (congrArg _ (P.sum_proj _)))
  rw [moduleCobd_bilinearProduct, hy, hb]
  refine (add_eq_left.2 ?_).trans rfl
  refine (congrArg (fun z ↦ (-1 : ℤ) ^ s • z) ?_).trans (smul_zero _)
  exact map_zero _

/-- **Classes that vanish on proper subgroups annihilate induced representations.** Let `M` be a
finite direct sum of submodules permuted by the discrete group `G` without a fixed summand and
`ξ ∈ Hˢ(BG; k)` a class that vanishes on all proper orbits. Then `ξ ∪ u = 0` for all
`u ∈ H^q(BG; M)`. -/
theorem coefficientProduct_eq_zero (h : IsProperlyInduced ρ) {s : ℕ}
    {ξ : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) s} (hξ : VanishesOnProperOrbits G ξ)
    (q : ℕ) (u : (componentSystem ρ).cohomology q) : coefficientProduct ρ ξ q u = 0 := by
  obtain ⟨ι, _, _, P, hP⟩ := h.exists_projections
  let act : MulAction G ι := MulAction.compHom ι (QuotientGroup.mk' (Subgroup.pathComponentOne G))
  have hι (i : ι) : ∃ g : G, g • i ≠ i := by
    obtain ⟨a, ha⟩ := hP i
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    exact ⟨g, ha⟩
  obtain ⟨a, rfl⟩ := surjective_normalizedClass ξ
  obtain ⟨x, hx, rfl⟩ := exists_kerClass u
  rw [coefficientProduct_kerClass]
  cases s with
  | zero =>
    have h₂ : cochainProduct ρ a x = 0 := by
      refine liftValue_ext ρ fun e ↦ ?_
      rw [liftValue_cochainProduct, map_zero]
      cases isEmpty_or_nonempty ι with
      | inl _ =>
        rw [← P.sum_proj (liftValue ρ (simplexBack 0 q _ e) x), Finset.univ_eq_empty,
          Finset.sum_empty, smul_zero]
      | inr hne =>
        obtain ⟨i⟩ := hne
        obtain ⟨g, hg⟩ := hι i
        rw [eq_zero_of_cohomologyMap_eq_zero a (hξ (stabilizer G i) fun h ↦
          hg (mem_stabilizer_iff.1 (h ▸ Subgroup.mem_top g)))]
        exact zero_smul _ _
    exact (kerClass_congr h₂ _).trans (kerClass_zero _)
  | succ s =>
    obtain ⟨b, hb, hb'⟩ := exists_compatible_cochains hι a hξ
    obtain ⟨w, hw⟩ := exists_d_eq_localCup ρ P a b hb hb' x hx
    have key : ∀ (n : ℕ) (hn : s + 1 + q = n) (hn' : s + q + 1 = n) h,
        kerClass (localCup (L₁ := (constantFunctor (TopCat.of (MilnorJoin.Base G))).obj kk)
          (λ_ (componentSystem ρ)).hom hn (constantCocycle _ a).1 x) h = 0 := by
      rintro _ hn rfl h
      exact (kerClass_eq_zero_iff _ _).2 ⟨w, hw⟩
    exact key _ rfl (by omega) _

/-- **Nilpotent operation.** Let `M` be a representation with a filtration of length `r` whose
quotients are direct sums of representations induced from proper subgroups of the discrete group `G`
and `ξ ∈ Hˢ(BG; k)` a class that vanishes on all proper orbits. Then
`ξ ∪ (ξ ∪ ⋯ ∪ (ξ ∪ u)) = 0`, with `r` factors `ξ`, for all `u ∈ H^q(BG; M)`. -/
theorem isKilledBy_of_hasInducedFiltration {s : ℕ}
    {ξ : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) s} (hξ : VanishesOnProperOrbits G ξ)
    {r : ℕ} : ∀ {M : Type} [AddCommGroup M] [Module k M]
      (ρ : Representation k (G ⧸ Subgroup.pathComponentOne G) M), HasInducedFiltration ρ r →
        ∀ q u, IsKilledBy (coefficientProduct ρ ξ) r q u := by
  induction r with
  | zero =>
    intro M _ _ ρ hρ q u
    have := hasInducedFiltration_zero_iff.1 hρ
    obtain ⟨x, hx, rfl⟩ := exists_kerClass u
    have h : x = 0 := liftValue_ext ρ fun _ ↦ Subsingleton.elim _ _
    exact (kerClass_congr h _).trans (kerClass_zero _)
  | succ r ih =>
    intro M _ _ ρ hρ q u
    obtain ⟨N, hN, hQ⟩ := hasInducedFiltration_succ_iff.1 hρ
    let η : M →ₗ[k] M ⧸ N.toSubmodule := N.toSubmodule.mkQ
    have hη (a m) : η (ρ a m) = N.quotient a (η m) := rfl
    let j : N.toSubmodule →ₗ[k] M := N.toSubmodule.subtype
    have hj (a m) : j (N.toRepresentation a m) = ρ a (j m) := rfl
    have h₁ : cohomologyCoefficientMap (componentSystemMap η hη) (s + q)
        (coefficientProduct ρ ξ q u) = 0 :=
      (cohomologyCoefficientMap_coefficientProduct η hη ξ u).trans
        (coefficientProduct_eq_zero _ hQ hξ q _)
    obtain ⟨v, hv⟩ := exists_cohomologyCoefficientMap_eq η hη j hj (Submodule.mkQ_surjective _)
      Subtype.val_injective (fun m ↦ (Submodule.Quotient.mk_eq_zero _).trans
        ⟨fun h ↦ ⟨⟨m, h⟩, rfl⟩, fun ⟨n, hn⟩ ↦ hn ▸ n.2⟩) _ h₁
    have h₂ := (ih N.toRepresentation hN (s + q) v).map (t := 0) (m' := coefficientProduct ρ ξ)
      (fun q q' h ↦ h ▸ (cohomologyCoefficientMap (componentSystemMap j hj) q).hom)
      (by rintro q _ rfl x; exact Or.inl (cohomologyCoefficientMap_coefficientProduct j hj ξ x))
      (add_zero _)
    change IsKilledBy (coefficientProduct ρ ξ) r (s + q) (coefficientProduct ρ ξ q u)
    rw [← hv]
    exact h₂

/-- **Nilpotent operation.** A class that vanishes on all proper orbits of a discrete group acts
nilpotently on the cohomology with coefficients in a representation with a finite filtration whose
quotients are direct sums of representations induced from proper subgroups. -/
theorem exists_isKilledBy (h : IsFilteredInduced ρ) {s : ℕ}
    {ξ : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) s} (hξ : VanishesOnProperOrbits G ξ) :
    ∃ d, ∀ q u, IsKilledBy (coefficientProduct ρ ξ) d q u :=
  h.imp fun _ hr ↦ isKilledBy_of_hasInducedFiltration hξ ρ hr

end Product

end JoinBorel

end TopComb
