module

public import TopComb.CechBorel.TupleOperators
public import TopComb.Cech.Refinement
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

@[expose] public section

/-!
# Exact sequences of equivariant tuple cohomology

* `CechBorel.tripleShortExact`: for complexes `N ≤ L ≤ K` on the vertices `W` of a group `G`,
  with `L` invariant, restriction of equivariant tuple cochains gives a short exact sequence
  `0 → C(K, L; ρ) → C(K, N; ρ) → C(L, N; ρ) → 0` of cochain complexes; a cochain on the tuples of
  `L` is extended by zero. Its connecting map is `CechBorel.tripleConnecting`.
* `CechBorel.coeffShortExact`: a short exact sequence `0 → M' → M → M'' → 0` of representations
  gives a short exact sequence `0 → C(K, L; ρ') → C(K, L; ρ) → C(K, L; ρ'') → 0` when `G` acts
  freely on the tuples of `K` that span no face of `L`: a cochain is lifted on representatives of
  the free orbits. Its connecting map is `CechBorel.coeffConnecting`.

Both connecting maps are computed on cocycles by the usual rule: lift the cocycle, take the
coboundary, and read it in the subcomplex (`CechBorel.tripleConnecting_cocycleClass`,
`CechBorel.coeffConnecting_cocycleClass`). Both are natural
(`CechBorel.tripleConnecting_naturality`, `CechBorel.coeffConnecting_naturality`).
-/

noncomputable section

open CategoryTheory Finset Finsupp TopComb.Smith

namespace TopComb.CechBorel

universe u v

section Connecting

variable {R : Type v} [CommRing R]
  {W₁ W₂ W₃ : Type u} {G₁ G₂ G₃ : Type} [Group G₁] [Group G₂] [Group G₃]
  [MulAction G₁ W₁] [MulAction G₂ W₂] [MulAction G₃ W₃] {M₁ M₂ M₃ : ModuleCat.{max u v} R}
  {ρ₁ : Representation R G₁ M₁} {ρ₂ : Representation R G₂ M₂} {ρ₃ : Representation R G₃ M₃}
  {K₁ L₁ : PreAbstractSimplicialComplex W₁} {K₂ L₂ : PreAbstractSimplicialComplex W₂}
  {K₃ L₃ : PreAbstractSimplicialComplex W₃}

/-- **The connecting map on cocycles**, for a short exact sequence of complexes of equivariant
tuple cochains: if `b` lifts the cocycle `c` and the cocycle `e` maps to `δb`, the connecting map
sends the class of `c` to the class of `e`. -/
theorem δ_cocycleClass {i : cochainComplex K₁ L₁ ρ₁ ⟶ cochainComplex K₂ L₂ ρ₂}
    {j : cochainComplex K₂ L₂ ρ₂ ⟶ cochainComplex K₃ L₃ ρ₃} {h : i ≫ j = 0}
    (hS : (ShortComplex.mk i j h).ShortExact) {n : ℕ} (c : cocycles K₃ L₃ ρ₃ n)
    (b : cochains K₂ L₂ ρ₂ n) (hb : (j.f n).hom b = c.1) (e : cocycles K₁ L₁ ρ₁ (n + 1))
    (he : (i.f (n + 1)).hom e.1 = coboundary K₂ L₂ ρ₂ n b) :
    (hS.δ n (n + 1) rfl).hom (cocycleClass K₃ L₃ ρ₃ n c) = cocycleClass K₁ L₁ ρ₁ (n + 1) e := by
  have hc := (cochainComplex_d_apply c.1).trans (mem_cocycles.1 c.2)
  have he' := (cochainComplex_d_apply e.1).trans (mem_cocycles.1 e.2)
  refine (congrArg _ (homologyπ_moduleCatCyclesMk c hc)).symm.trans (Eq.trans ?_
    (homologyπ_moduleCatCyclesMk e he'))
  refine hS.moduleCat_δ_homologyπ n (n + 1) rfl
    ((cochainComplex K₃ L₃ ρ₃).moduleCatCyclesMk c.1 (n + 1) (next_nat n) hc) b ?_
    ((cochainComplex K₁ L₁ ρ₁).moduleCatCyclesMk e.1 (n + 2) (next_nat (n + 1)) he') ?_
  · exact hb.trans ((cochainComplex K₃ L₃ ρ₃).iCycles_moduleCatCyclesMk n c.1 _ _ hc).symm
  · refine Eq.trans (congrArg _ (HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _)) ?_
    exact he.trans (cochainComplex_d_apply b).symm

/-- **Short exact sequences of complexes of modules, on elements.** -/
theorem shortExact_of_forall {S : ShortComplex (CochainComplex (ModuleCat.{max u v} R) ℕ)}
    (hf : ∀ n, Function.Injective (S.f.f n).hom)
    (hfg : ∀ n, Function.Exact (S.f.f n).hom (S.g.f n).hom)
    (hg : ∀ n, Function.Surjective (S.g.f n).hom) : S.ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact S fun n => ?_
  have : Mono ((S.map (HomologicalComplex.eval (ModuleCat.{max u v} R) _ n)).f) :=
    (ModuleCat.mono_iff_injective _).2 (hf n)
  have : Epi ((S.map (HomologicalComplex.eval (ModuleCat.{max u v} R) _ n)).g) :=
    (ModuleCat.epi_iff_surjective _).2 (hg n)
  exact ⟨(ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 (hfg n)⟩

end Connecting

section Triple

variable {W : Type u} {G : Type} [Group G] [MulAction G W] {R : Type v} [CommRing R]
  {M : ModuleCat.{max u v} R} (K : PreAbstractSimplicialComplex W)
  {L N : PreAbstractSimplicialComplex W} (ρ : Representation R G M)

/-- **Restriction of equivariant tuple cochains** from a pair `(K, L)` to a pair `(K', L')` of
smaller complexes. -/
def restrictMap {K L K' L' : PreAbstractSimplicialComplex W} (ρ : Representation R G M)
    (hK : K' ≤ K) (hL : L' ≤ L) : cochainComplex K L ρ ⟶ cochainComplex K' L' ρ :=
  cochainMap (MonoidHom.id G) id (fun _ _ => rfl) (Carries.id_of_le hK) (Carries.id_of_le hL)
    LinearMap.id fun _ _ => rfl

theorem restrictMap_apply {K L K' L' : PreAbstractSimplicialComplex W} (hK : K' ≤ K) (hL : L' ≤ L)
    {n : ℕ} (c : cochains K L ρ n) (w : Tuple K' n) :
    (show cochains K' L' ρ n from ((restrictMap ρ hK hL).f n).hom c).1 w =
      c.1 ⟨w.1, w.2.mono hK⟩ :=
  rfl

/-- **The sequence of a triple** `N ≤ L ≤ K`: `C(K, L; ρ) → C(K, N; ρ) → C(L, N; ρ)`. -/
def tripleShortComplex (hLK : L ≤ K) (hNL : N ≤ L) :
    ShortComplex (CochainComplex (ModuleCat.{max u v} R) ℕ) :=
  ShortComplex.mk (restrictMap ρ (le_refl K) hNL) (restrictMap ρ hLK (le_refl N)) <|
    HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext <| LinearMap.ext
      fun c : cochains K L ρ n => Subtype.ext <| funext fun w => cochains_eq_zero c w.2

variable {K}

/-- **The sequence of a triple is short exact**: `0 → C(K, L; ρ) → C(K, N; ρ) → C(L, N; ρ) → 0`
for `N ≤ L ≤ K` with `L` invariant. -/
theorem tripleShortExact (hLK : L ≤ K) (hNL : N ≤ L)
    (hinv : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans L w → Spans L (g • w)) :
    (tripleShortComplex K ρ hLK hNL).ShortExact := by
  classical
  refine shortExact_of_forall (fun n a b h => ?_) (fun n c => ⟨fun h => ?_, ?_⟩) fun n c => ?_
  · exact Subtype.ext (congrArg Subtype.val h :)
  · let c' : cochains K N ρ n := c
    refine ⟨(⟨c'.1, c'.2.1, fun w hw => ?_⟩ : cochains K L ρ n), rfl⟩
    exact congrFun (congrArg Subtype.val h) (⟨w.1, hw⟩ : Tuple L n)
  · rintro ⟨a, rfl⟩
    exact Subtype.ext (funext fun w => cochains_eq_zero (show cochains K L ρ n from a) w.2)
  · let c' : cochains L N ρ n := c
    have hiff : ∀ (g : G) {w w' : Tuple K n}, w'.1 = g • w.1 → (Spans L w'.1 ↔ Spans L w.1) :=
      fun g w w' h => ⟨fun hw => by
        have := hinv g⁻¹ hw
        rwa [h, inv_smul_smul] at this, fun hw => h ▸ hinv g hw⟩
    let e : Tuple K n → M := fun w => if h : Spans L w.1 then c'.1 ⟨w.1, h⟩ else 0
    have he : ∀ w (h : Spans L w.1), e w = c'.1 ⟨w.1, h⟩ := fun w h => dite_eq_left h
    have he' : ∀ w, ¬ Spans L w.1 → e w = 0 := fun w h => dite_eq_right h
    refine ⟨(⟨e, fun g x y h => ?_, fun w hw => ?_⟩ : cochains K N ρ n),
      Subtype.ext (funext fun w => he _ w.2)⟩
    · by_cases hx : Spans L x.1
      · rw [he x hx, he y ((hiff g h).2 hx)]
        exact cochains_smul c' g h
      · rw [he' x hx, he' y fun hy => hx ((hiff g h).1 hy), map_zero]
    · rw [he w (hw.mono hNL)]
      exact cochains_eq_zero c' hw

/-- **The connecting map of a triple** `N ≤ L ≤ K`, `L` invariant:
`Hⁿ(L, N; ρ) → Hⁿ⁺¹(K, L; ρ)`. -/
def tripleConnecting (hLK : L ≤ K) (hNL : N ≤ L)
    (hinv : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans L w → Spans L (g • w)) (n : ℕ) :
    tupleCohomology L N ρ n ⟶ tupleCohomology K L ρ (n + 1) :=
  (tripleShortExact ρ hLK hNL hinv).δ n (n + 1) rfl

variable {ρ}

/-- **The connecting map of a triple on cocycles**: if a cochain `b` of `(K, N)` restricts to the
cocycle `c` of `(L, N)` and the cocycle `e` of `(K, L)` is `δb`, the class of `c` goes to the class
of `e`. -/
theorem tripleConnecting_cocycleClass (hLK : L ≤ K) (hNL : N ≤ L)
    (hinv : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans L w → Spans L (g • w)) {n : ℕ}
    (c : cocycles L N ρ n) (b : cochains K N ρ n)
    (hb : ∀ w : Tuple L n, b.1 ⟨w.1, w.2.mono hLK⟩ = c.1.1 w) (e : cocycles K L ρ (n + 1))
    (he : ∀ w, e.1.1 w = (coboundary K N ρ n b).1 w) :
    (tripleConnecting ρ hLK hNL hinv n).hom (cocycleClass L N ρ n c) =
      cocycleClass K L ρ (n + 1) e :=
  δ_cocycleClass (tripleShortExact ρ hLK hNL hinv) c b (Subtype.ext (funext hb)) e
    (Subtype.ext (funext he))

variable (ρ)

/-- **The restriction map** `Hⁿ(K, L; ρ) → Hⁿ(K', L'; ρ)` for `K' ≤ K` and `L' ≤ L`. -/
def restrictCohomology {K L K' L' : PreAbstractSimplicialComplex W} (ρ : Representation R G M)
    (hK : K' ≤ K) (hL : L' ≤ L) (n : ℕ) : tupleCohomology K L ρ n ⟶ tupleCohomology K' L' ρ n :=
  HomologicalComplex.homologyMap (restrictMap ρ hK hL) n

/-- Exactness of `Hⁿ(K, L; ρ) → Hⁿ(K, N; ρ) → Hⁿ(L, N; ρ)`. -/
theorem exact_triple₂ (hLK : L ≤ K) (hNL : N ≤ L)
    (hinv : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans L w → Spans L (g • w)) (n : ℕ) :
    Function.Exact (restrictCohomology ρ (le_refl K) hNL n).hom
      (restrictCohomology ρ hLK (le_refl N) n).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((tripleShortExact ρ hLK hNL hinv).homology_exact₂ n)

/-- Exactness of `Hⁿ(K, N; ρ) → Hⁿ(L, N; ρ) → Hⁿ⁺¹(K, L; ρ)`. -/
theorem exact_triple₃ (hLK : L ≤ K) (hNL : N ≤ L)
    (hinv : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans L w → Spans L (g • w)) (n : ℕ) :
    Function.Exact (restrictCohomology ρ hLK (le_refl N) n).hom
      (tripleConnecting ρ hLK hNL hinv n).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((tripleShortExact ρ hLK hNL hinv).homology_exact₃ n (n + 1) rfl)

/-- Exactness of `Hⁿ(L, N; ρ) → Hⁿ⁺¹(K, L; ρ) → Hⁿ⁺¹(K, N; ρ)`. -/
theorem exact_triple₁ (hLK : L ≤ K) (hNL : N ≤ L)
    (hinv : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans L w → Spans L (g • w)) (n : ℕ) :
    Function.Exact (tripleConnecting ρ hLK hNL hinv n).hom
      (restrictCohomology ρ (le_refl K) hNL (n + 1)).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((tripleShortExact ρ hLK hNL hinv).homology_exact₁ n (n + 1) rfl)

end Triple

section TripleNaturality

variable {W₁ W₂ : Type u} {G₁ G₂ : Type} [Group G₁] [Group G₂] [MulAction G₁ W₁]
  [MulAction G₂ W₂] {R : Type v} [CommRing R] {M₁ M₂ : ModuleCat.{max u v} R}
  {ρ₁ : Representation R G₁ M₁} {ρ₂ : Representation R G₂ M₂}
  {K₁ L₁ N₁ : PreAbstractSimplicialComplex W₁} {K₂ L₂ N₂ : PreAbstractSimplicialComplex W₂}

/-- Restriction commutes with the maps of equivariant maps of vertices. -/
theorem restrictCohomology_naturality {K₁' L₁' : PreAbstractSimplicialComplex W₁}
    {K₂' L₂' : PreAbstractSimplicialComplex W₂} (α : G₁ →* G₂) (f : W₁ → W₂)
    (hf : ∀ g w, f (g • w) = α g • f w) (hK : Carries f K₁ K₂) (hL : Carries f L₁ L₂)
    (hK' : Carries f K₁' K₂') (hL' : Carries f L₁' L₂') (φ : M₂ →ₗ[R] M₁)
    (hφ : ∀ g m, φ (ρ₂ (α g) m) = ρ₁ g (φ m)) (h₁ : K₁' ≤ K₁) (h₂ : L₁' ≤ L₁) (h₁' : K₂' ≤ K₂)
    (h₂' : L₂' ≤ L₂) (n : ℕ) :
    restrictCohomology ρ₂ h₁' h₂' n ≫ tupleCohomologyMap α f hf hK' hL' φ hφ n =
      tupleCohomologyMap α f hf hK hL φ hφ n ≫ restrictCohomology ρ₁ h₁ h₂ n := by
  refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    (Eq.trans ?_ (HomologicalComplex.homologyMap_comp _ _ n))
  exact congrArg (HomologicalComplex.homologyMap · n) (HomologicalComplex.hom_ext _ _ fun _ => rfl)

/-- **Naturality of the connecting map of a triple** in equivariant maps of vertices and of
coefficients. -/
theorem tripleConnecting_naturality (α : G₁ →* G₂) (f : W₁ → W₂)
    (hf : ∀ g w, f (g • w) = α g • f w) (hK : Carries f K₁ K₂) (hL : Carries f L₁ L₂)
    (hN : Carries f N₁ N₂) (φ : M₂ →ₗ[R] M₁) (hφ : ∀ g m, φ (ρ₂ (α g) m) = ρ₁ g (φ m))
    (hLK₁ : L₁ ≤ K₁) (hNL₁ : N₁ ≤ L₁)
    (hinv₁ : ∀ (g : G₁) {n : ℕ} {w : Fin (n + 1) → W₁}, Spans L₁ w → Spans L₁ (g • w))
    (hLK₂ : L₂ ≤ K₂) (hNL₂ : N₂ ≤ L₂)
    (hinv₂ : ∀ (g : G₂) {n : ℕ} {w : Fin (n + 1) → W₂}, Spans L₂ w → Spans L₂ (g • w)) (n : ℕ) :
    tripleConnecting ρ₂ hLK₂ hNL₂ hinv₂ n ≫ tupleCohomologyMap α f hf hK hL φ hφ (n + 1) =
      tupleCohomologyMap α f hf hL hN φ hφ n ≫ tripleConnecting ρ₁ hLK₁ hNL₁ hinv₁ n :=
  HomologicalComplex.HomologySequence.δ_naturality
    (S₁ := tripleShortComplex K₂ ρ₂ hLK₂ hNL₂) (S₂ := tripleShortComplex K₁ ρ₁ hLK₁ hNL₁)
    { τ₁ := cochainMap α f hf hK hL φ hφ
      τ₂ := cochainMap α f hf hK hN φ hφ
      τ₃ := cochainMap α f hf hL hN φ hφ
      comm₁₂ := HomologicalComplex.hom_ext _ _ fun _ => rfl
      comm₂₃ := HomologicalComplex.hom_ext _ _ fun _ => rfl }
    (tripleShortExact ρ₂ hLK₂ hNL₂ hinv₂) (tripleShortExact ρ₁ hLK₁ hNL₁ hinv₁) n (n + 1) rfl

end TripleNaturality

section Coefficients

variable {W : Type u} {G : Type} [Group G] [MulAction G W] {R : Type v} [CommRing R]
  {M₁ M₂ M₃ : ModuleCat.{max u v} R} {K L : PreAbstractSimplicialComplex W}
  {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂} {ρ₃ : Representation R G M₃}

/-- **Change of coefficients**: `c ↦ φ ∘ c` for an equivariant linear map `φ`. -/
def coeffMap (K L : PreAbstractSimplicialComplex W) (φ : M₁ →ₗ[R] M₂)
    (hφ : ∀ (g : G) m, φ (ρ₁ g m) = ρ₂ g (φ m)) : cochainComplex K L ρ₁ ⟶ cochainComplex K L ρ₂ :=
  cochainMap (MonoidHom.id G) id (fun _ _ => rfl) (Carries.id_of_le le_rfl)
    (Carries.id_of_le le_rfl) φ hφ

theorem coeffMap_apply (φ : M₁ →ₗ[R] M₂) (hφ : ∀ (g : G) m, φ (ρ₁ g m) = ρ₂ g (φ m)) {n : ℕ}
    (c : cochains K L ρ₁ n) (w : Tuple K n) :
    (show cochains K L ρ₂ n from ((coeffMap K L φ hφ).f n).hom c).1 w = φ (c.1 w) :=
  rfl

/-- **The map of a change of coefficients** in equivariant tuple cohomology. -/
abbrev coeffTupleMap (K L : PreAbstractSimplicialComplex W) (φ : M₁ →ₗ[R] M₂)
    (hφ : ∀ (g : G) m, φ (ρ₁ g m) = ρ₂ g (φ m)) (n : ℕ) :
    tupleCohomology K L ρ₁ n ⟶ tupleCohomology K L ρ₂ n :=
  HomologicalComplex.homologyMap (coeffMap K L φ hφ) n

/-- Changes of coefficients commute with the maps of equivariant maps of vertices. -/
theorem coeffTupleMap_naturality {W' : Type u} {G' : Type} [Group G'] [MulAction G' W']
    {M₁' M₂' : ModuleCat.{max u v} R} {K' L' : PreAbstractSimplicialComplex W'}
    {ρ₁' : Representation R G' M₁'} {ρ₂' : Representation R G' M₂'} (α : G →* G') (f : W → W')
    (hf : ∀ g w, f (g • w) = α g • f w) (hfK : Carries f K K') (hfL : Carries f L L')
    (φ₁ : M₁' →ₗ[R] M₁) (hφ₁ : ∀ g m, φ₁ (ρ₁' (α g) m) = ρ₁ g (φ₁ m)) (φ₂ : M₂' →ₗ[R] M₂)
    (hφ₂ : ∀ g m, φ₂ (ρ₂' (α g) m) = ρ₂ g (φ₂ m)) (ψ : M₁ →ₗ[R] M₂)
    (hψ : ∀ (g : G) m, ψ (ρ₁ g m) = ρ₂ g (ψ m)) (ψ' : M₁' →ₗ[R] M₂')
    (hψ' : ∀ (g : G') m, ψ' (ρ₁' g m) = ρ₂' g (ψ' m)) (h : ∀ m, φ₂ (ψ' m) = ψ (φ₁ m)) (n : ℕ) :
    coeffTupleMap K' L' ψ' hψ' n ≫ tupleCohomologyMap α f hf hfK hfL φ₂ hφ₂ n =
      tupleCohomologyMap α f hf hfK hfL φ₁ hφ₁ n ≫ coeffTupleMap K L ψ hψ n := by
  refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    (Eq.trans ?_ (HomologicalComplex.homologyMap_comp _ _ n))
  exact congrArg (HomologicalComplex.homologyMap · n) (HomologicalComplex.hom_ext _ _ fun n =>
    ModuleCat.hom_ext <| LinearMap.ext fun _ : cochains K' L' ρ₁' n =>
      Subtype.ext <| funext fun _ => h _)

variable (i : M₁ →ₗ[R] M₂) (hi : ∀ (g : G) m, i (ρ₁ g m) = ρ₂ g (i m)) (q : M₂ →ₗ[R] M₃)
  (hq : ∀ (g : G) m, q (ρ₂ g m) = ρ₃ g (q m))

variable (K L) in
/-- **The sequence of coefficients**: `C(K, L; ρ₁) → C(K, L; ρ₂) → C(K, L; ρ₃)`. -/
def coeffShortComplex (hiq : ∀ m, q (i m) = 0) :
    ShortComplex (CochainComplex (ModuleCat.{max u v} R) ℕ) :=
  ShortComplex.mk (coeffMap K L i hi) (coeffMap K L q hq) <|
    HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext <| LinearMap.ext
      fun c : cochains K L ρ₁ n => Subtype.ext <| funext fun w => hiq (c.1 w)

/-- **The sequence of coefficients is short exact** if `0 → M₁ → M₂ → M₃ → 0` is a short exact
sequence of representations, `K` and `L` are invariant and `G` acts freely on the tuples of `K`
that span no face of `L`. -/
theorem coeffShortExact (hinj : Function.Injective i) (hexact : Function.Exact i q)
    (hsurj : Function.Surjective q)
    (hK : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans K w → Spans K (g • w))
    (hL : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans L w → Spans L (g • w))
    (hfree : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans K w → ¬ Spans L w → g • w = w →
      g = 1) :
    (coeffShortComplex K L i hi q hq hexact.apply_apply_eq_zero).ShortExact := by
  refine shortExact_of_forall (fun n a b h => ?_) (fun n c => ⟨fun h => ?_, ?_⟩) fun n c => ?_
  · refine Subtype.ext (funext fun w => hinj ?_)
    exact congrFun (congrArg Subtype.val h) w
  · let c' : cochains K L ρ₂ n := c
    choose a ha using fun w => (hexact (c'.1 w)).1 (congrFun (congrArg Subtype.val h) w)
    refine ⟨(⟨a, fun g x y h => hinj ?_, fun x hx => hinj ?_⟩ : cochains K L ρ₁ n),
      Subtype.ext (funext ha)⟩
    · rw [ha, hi, ha, cochains_smul c' g h]
    · rw [ha, map_zero, cochains_eq_zero c' hx]
  · rintro ⟨a, rfl⟩
    exact Subtype.ext (funext fun w =>
      hexact.apply_apply_eq_zero ((show cochains K L ρ₁ n from a).1 w))
  · let c' : cochains K L ρ₃ n := c
    let _ : MulAction G (Tuple K n) :=
      { smul := fun g w => ⟨g • w.1, hK g w.2⟩
        one_smul := fun w => Subtype.ext (one_smul G w.1)
        mul_smul := fun g h w => Subtype.ext (mul_smul g h w.1) }
    let _ : MulAction G M₂ :=
      { smul := fun g m => ρ₂ g m
        one_smul := fun m => by
          change ρ₂ 1 m = m
          rw [map_one]
          rfl
        mul_smul := fun g h m => by
          change ρ₂ (g * h) m = ρ₂ g (ρ₂ h m)
          rw [map_mul]
          rfl }
    have hrel : ∀ (g : G) (w : Tuple K n) (m : M₂), (q m = c'.1 w ∧ (Spans L w.1 → m = 0)) →
        q (g • m) = c'.1 (g • w) ∧ (Spans L (g • w).1 → g • m = 0) := fun g w m h => by
      refine ⟨(hq g m).trans ((congrArg (ρ₃ g) h.1).trans (cochains_smul c' g rfl).symm),
        fun hw => ?_⟩
      have hw' : Spans L w.1 := by
        have := hL g⁻¹ hw
        rwa [show (g • w).1 = g • w.1 from rfl, inv_smul_smul] at this
      exact (congrArg (ρ₂ g) (h.2 hw')).trans (map_zero _)
    have hfix : ∀ (g : G) (w : Tuple K n) (m : M₂), (q m = c'.1 w ∧ (Spans L w.1 → m = 0)) →
        g • w = w → g • m = m := fun g w m h hg => by
      by_cases hw : Spans L w.1
      · rw [h.2 hw]
        exact map_zero (ρ₂ g)
      · obtain rfl := hfree g w.2 hw (congrArg Subtype.val hg)
        exact one_smul G m
    have hex : ∀ w : Tuple K n, ∃ m : M₂, q m = c'.1 w ∧ (Spans L w.1 → m = 0) := fun w => by
      by_cases hw : Spans L w.1
      · exact ⟨0, by rw [map_zero, cochains_eq_zero c' hw], fun _ => rfl⟩
      · obtain ⟨m, hm⟩ := hsurj (c'.1 w)
        exact ⟨m, hm, fun h => absurd h hw⟩
    obtain ⟨b, hb, hbe⟩ := Cech.exists_equivariant_of_rel _ hrel hfix hex
    refine ⟨(⟨b, fun g x y h => ?_, fun x hx => (hb x).2 hx⟩ : cochains K L ρ₂ n),
      Subtype.ext (funext fun w => (hb w).1)⟩
    obtain rfl : y = g • x := Subtype.ext h
    exact hbe g x

/-- **The connecting map of a sequence of coefficients** `0 → M₁ → M₂ → M₃ → 0`:
`Hⁿ(K, L; ρ₃) → Hⁿ⁺¹(K, L; ρ₁)`, for a free action on the relative tuples. -/
def coeffConnecting (hinj : Function.Injective i) (hexact : Function.Exact i q)
    (hsurj : Function.Surjective q)
    (hK : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans K w → Spans K (g • w))
    (hL : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans L w → Spans L (g • w))
    (hfree : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans K w → ¬ Spans L w → g • w = w →
      g = 1) (n : ℕ) : tupleCohomology K L ρ₃ n ⟶ tupleCohomology K L ρ₁ (n + 1) :=
  (coeffShortExact i hi q hq hinj hexact hsurj hK hL hfree).δ n (n + 1) rfl

/-- **The connecting map of coefficients on cocycles**: if `q ∘ b` is the cocycle `c` and
`i ∘ e = δb` for a cocycle `e`, the class of `c` goes to the class of `e`. -/
theorem coeffConnecting_cocycleClass (hinj : Function.Injective i) (hexact : Function.Exact i q)
    (hsurj : Function.Surjective q)
    (hK : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans K w → Spans K (g • w))
    (hL : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans L w → Spans L (g • w))
    (hfree : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans K w → ¬ Spans L w → g • w = w →
      g = 1) {n : ℕ} (c : cocycles K L ρ₃ n) (b : cochains K L ρ₂ n)
    (hb : ∀ w, q (b.1 w) = c.1.1 w) (e : cocycles K L ρ₁ (n + 1))
    (he : ∀ w, i (e.1.1 w) = (coboundary K L ρ₂ n b).1 w) :
    (coeffConnecting i hi q hq hinj hexact hsurj hK hL hfree n).hom (cocycleClass K L ρ₃ n c) =
      cocycleClass K L ρ₁ (n + 1) e :=
  δ_cocycleClass (coeffShortExact i hi q hq hinj hexact hsurj hK hL hfree) c b
    (Subtype.ext (funext hb)) e (Subtype.ext (funext he))

section Exact

variable (hinj : Function.Injective i) (hexact : Function.Exact i q)
  (hsurj : Function.Surjective q)
  (hK : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans K w → Spans K (g • w))
  (hL : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans L w → Spans L (g • w))
  (hfree : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans K w → ¬ Spans L w → g • w = w → g = 1)
include hinj hexact hsurj hK hL hfree

/-- Exactness of `Hⁿ(K, L; ρ₁) → Hⁿ(K, L; ρ₂) → Hⁿ(K, L; ρ₃)`. -/
theorem exact_coeff₂ (n : ℕ) :
    Function.Exact (coeffTupleMap K L i hi n).hom
      (coeffTupleMap K L q hq n).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((coeffShortExact i hi q hq hinj hexact hsurj hK hL hfree).homology_exact₂ n)

/-- Exactness of `Hⁿ(K, L; ρ₂) → Hⁿ(K, L; ρ₃) → Hⁿ⁺¹(K, L; ρ₁)`. -/
theorem exact_coeff₃ (n : ℕ) :
    Function.Exact (coeffTupleMap K L q hq n).hom
      (coeffConnecting i hi q hq hinj hexact hsurj hK hL hfree n).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((coeffShortExact i hi q hq hinj hexact hsurj hK hL hfree).homology_exact₃ n (n + 1) rfl)

/-- Exactness of `Hⁿ(K, L; ρ₃) → Hⁿ⁺¹(K, L; ρ₁) → Hⁿ⁺¹(K, L; ρ₂)`. -/
theorem exact_coeff₁ (n : ℕ) :
    Function.Exact (coeffConnecting i hi q hq hinj hexact hsurj hK hL hfree n).hom
      (coeffTupleMap K L i hi (n + 1)).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((coeffShortExact i hi q hq hinj hexact hsurj hK hL hfree).homology_exact₁ n (n + 1) rfl)

end Exact

end Coefficients

section CoefficientNaturality

variable {W W' : Type u} {G G' : Type} [Group G] [Group G'] [MulAction G W] [MulAction G' W']
  {R : Type v} [CommRing R] {M₁ M₂ M₃ M₁' M₂' M₃' : ModuleCat.{max u v} R}
  {K L : PreAbstractSimplicialComplex W} {K' L' : PreAbstractSimplicialComplex W'}
  {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂} {ρ₃ : Representation R G M₃}
  {ρ₁' : Representation R G' M₁'} {ρ₂' : Representation R G' M₂'}
  {ρ₃' : Representation R G' M₃'}
  (i : M₁ →ₗ[R] M₂) (hi : ∀ (g : G) m, i (ρ₁ g m) = ρ₂ g (i m)) (q : M₂ →ₗ[R] M₃)
  (hq : ∀ (g : G) m, q (ρ₂ g m) = ρ₃ g (q m))
  (i' : M₁' →ₗ[R] M₂') (hi' : ∀ (g : G') m, i' (ρ₁' g m) = ρ₂' g (i' m)) (q' : M₂' →ₗ[R] M₃')
  (hq' : ∀ (g : G') m, q' (ρ₂' g m) = ρ₃' g (q' m))
  (hinj : Function.Injective i) (hexact : Function.Exact i q) (hsurj : Function.Surjective q)
  (hinj' : Function.Injective i') (hexact' : Function.Exact i' q')
  (hsurj' : Function.Surjective q')
  (hK : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans K w → Spans K (g • w))
  (hL : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans L w → Spans L (g • w))
  (hfree : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans K w → ¬ Spans L w → g • w = w → g = 1)
  (hK' : ∀ (g : G') {n : ℕ} {w : Fin (n + 1) → W'}, Spans K' w → Spans K' (g • w))
  (hL' : ∀ (g : G') {n : ℕ} {w : Fin (n + 1) → W'}, Spans L' w → Spans L' (g • w))
  (hfree' : ∀ (g : G') {n : ℕ} {w : Fin (n + 1) → W'}, Spans K' w → ¬ Spans L' w → g • w = w →
    g = 1)

/-- **Naturality of the connecting map of coefficients** in equivariant maps of vertices and maps
of sequences of coefficients. -/
theorem coeffConnecting_naturality (α : G →* G') (f : W → W') (hf : ∀ g w, f (g • w) = α g • f w)
    (hfK : Carries f K K') (hfL : Carries f L L') (φ₁ : M₁' →ₗ[R] M₁)
    (hφ₁ : ∀ g m, φ₁ (ρ₁' (α g) m) = ρ₁ g (φ₁ m)) (φ₂ : M₂' →ₗ[R] M₂)
    (hφ₂ : ∀ g m, φ₂ (ρ₂' (α g) m) = ρ₂ g (φ₂ m)) (φ₃ : M₃' →ₗ[R] M₃)
    (hφ₃ : ∀ g m, φ₃ (ρ₃' (α g) m) = ρ₃ g (φ₃ m)) (h₁₂ : ∀ m, φ₂ (i' m) = i (φ₁ m))
    (h₂₃ : ∀ m, φ₃ (q' m) = q (φ₂ m)) (n : ℕ) :
    coeffConnecting i' hi' q' hq' hinj' hexact' hsurj' hK' hL' hfree' n ≫
        tupleCohomologyMap α f hf hfK hfL φ₁ hφ₁ (n + 1) =
      tupleCohomologyMap α f hf hfK hfL φ₃ hφ₃ n ≫
        coeffConnecting i hi q hq hinj hexact hsurj hK hL hfree n :=
  HomologicalComplex.HomologySequence.δ_naturality
    (S₁ := coeffShortComplex K' L' i' hi' q' hq' hexact'.apply_apply_eq_zero)
    (S₂ := coeffShortComplex K L i hi q hq hexact.apply_apply_eq_zero)
    { τ₁ := cochainMap α f hf hfK hfL φ₁ hφ₁
      τ₂ := cochainMap α f hf hfK hfL φ₂ hφ₂
      τ₃ := cochainMap α f hf hfK hfL φ₃ hφ₃
      comm₁₂ := HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext <| LinearMap.ext
        fun _ : cochains K' L' ρ₁' n => Subtype.ext <| funext fun _ => (h₁₂ _).symm
      comm₂₃ := HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext <| LinearMap.ext
        fun _ : cochains K' L' ρ₂' n => Subtype.ext <| funext fun _ => (h₂₃ _).symm }
    (coeffShortExact i' hi' q' hq' hinj' hexact' hsurj' hK' hL' hfree')
    (coeffShortExact i hi q hq hinj hexact hsurj hK hL hfree) n (n + 1) rfl

end CoefficientNaturality

end TopComb.CechBorel
