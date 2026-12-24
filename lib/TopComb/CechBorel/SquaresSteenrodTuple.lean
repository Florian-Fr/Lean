module

public import TopComb.CechBorel.SquaresNorm
public import TopComb.CechBorel.SquaresTuple
public import TopComb.CechBorel.Coinduced

@[expose] public section

/-!
# Steenrod's map in equivariant tuple cohomology

Let `G = {1, T}` have order two, let `W` be a `G`-set with an equivariant map `θ : W → G`, and let
`V = (G → ℤ₂)` be the coinduced module. A cocycle `c` with values in `V` has the components `c_h`,
`h ∈ G`, and Steenrod's sum `∑ᵢ sigmaⁱ ∪ norm(c_h ∪ᵢ c_{Th})` is an invariant cocycle. Its class
depends only on the class of `c`, which gives the map

`CechBorel.tupleSteenrod : Hⁿ_G(K, L; V) → Hᴺ_G(K, L; ℤ₂)` (of interest for `N = 2n`).

* `CechBorel.tupleSteenrod_naturality`: naturality.
* `CechBorel.tupleSteenrod_fibre`: along a map to the vertices `w` with `θ(w) = 1` it becomes the
  product of the components `c₁ ∪ c_T`.
* `CechBorel.famClass_tot_const`: the sum for constant families, used for a trivial action.
-/

noncomputable section

open CategoryTheory TopComb.Smith Opposite

namespace TopComb.CechBorel

universe u

/-- The module `V = (G → ℤ₂)` with the translation action. -/
abbrev twoCoinduced (G : Type) [Group G] :
    Representation (ZMod 2) G (ModuleCat.of.{u} (ZMod 2) (G → fieldCoeff.{0, u} (ZMod 2))) :=
  coinduced G (fieldCoeff.{0, u} (ZMod 2))

section Families

variable {W : Type u} {G : Type} [Group G] [MulAction G W]
  {K L L₁ L₂ : PreAbstractSimplicialComplex W}

variable (K L) in
/-- **Equivariant families** `A = (A_h)` of cochains that vanish on `L`: `A_h(g w) = A_{hg}(w)`. -/
structure IsEquivariantFam (A : G → Steenrod.Cochains (tupleSet K)) : Prop where
  /-- The family is equivariant. -/
  smul : ∀ (h g : G) (n : ℕ) (x y : Tuple K n), y.1 = g • x.1 → A h n y = A (h * g) n x
  /-- The family vanishes on `L`. -/
  zero : ∀ (h : G) (n : ℕ) (x : Tuple K n), Spans L x.1 → A h n x = 0

theorem IsEquivariantFam.ev_smul {A : G → Steenrod.Cochains (tupleSet K)}
    (hA : IsEquivariantFam K L A) (h g : G) {n : ℕ} {x y : Tuple K n} (e : y.1 = g • x.1) :
    Steenrod.ev (K := tupleSet K) y (A h) = Steenrod.ev (K := tupleSet K) x (A (h * g)) := by
  refine Steenrod.Ch.hom_ext fun p f => ?_
  refine (Steenrod.ev_ch (K := tupleSet K) y (A h) f).trans
    (Eq.trans ?_ (Steenrod.ev_ch (K := tupleSet K) x (A (h * g)) f).symm)
  exact hA.smul h g p (x.comp f.toOrderHom) (y.comp f.toOrderHom)
    (congrArg (· ∘ f.toOrderHom) e)

theorem IsEquivariantFam.ev_eq_zero {A : G → Steenrod.Cochains (tupleSet K)}
    (hA : IsEquivariantFam K L A) (h : G) {n : ℕ} {x : Tuple K n} (e : Spans L x.1) :
    Steenrod.ev (K := tupleSet K) x (A h) = 0 := by
  refine Steenrod.Ch.hom_ext fun p f => ?_
  exact (Steenrod.ev_ch (K := tupleSet K) x (A h) f).trans
    (hA.zero h p (x.comp f.toOrderHom) (e.comp _))

theorem IsEquivariantFam.add {A B : G → Steenrod.Cochains (tupleSet K)}
    (hA : IsEquivariantFam K L A) (hB : IsEquivariantFam K L B) :
    IsEquivariantFam K L fun h => A h + B h :=
  ⟨fun h g n x y e => congrArg₂ (· + ·) (hA.smul h g n x y e) (hB.smul h g n x y e),
    fun h n x e => (congrArg₂ (· + ·) (hA.zero h n x e) (hB.zero h n x e)).trans (add_zero _)⟩

/-- The translate of an equivariant family. -/
theorem IsEquivariantFam.translate {A : G → Steenrod.Cochains (tupleSet K)}
    (hA : IsEquivariantFam K L A) (T : G) : IsEquivariantFam K L fun h => A (T * h) :=
  ⟨fun h g n x y e => (hA.smul (T * h) g n x y e).trans (by rw [mul_assoc]),
    fun h n x e => hA.zero (T * h) n x e⟩

theorem IsEquivariantFam.cupWith {A B : G → Steenrod.Cochains (tupleSet K)}
    (x : ℕ → (n : ℕ) → Steenrod.PC n) (i : ℕ) (hA : IsEquivariantFam K L A)
    (hB : IsEquivariantFam K L B) :
    IsEquivariantFam K L fun h => Steenrod.cupWith x i (A h) (B h) := by
  refine ⟨fun h g n y z e => ?_, fun h n y e => ?_⟩
  · change Steenrod.pr (K := tupleSet K) z _ _ _ = Steenrod.pr (K := tupleSet K) y _ _ _
    unfold Steenrod.pr
    rw [hA.ev_smul h g e, hB.ev_smul h g e]
  · have key : Steenrod.pr (K := tupleSet K) y (A h) (B h) = 0 :=
      TensorProduct.ext' fun u v => (Steenrod.pr_tmul (K := tupleSet K) y (A h) (B h) u v).trans (by
        rw [hA.ev_eq_zero h e, LinearMap.zero_apply, zero_mul]
        rfl)
    exact LinearMap.congr_fun key _

theorem IsEquivariantFam.cobd {A : G → Steenrod.Cochains (tupleSet K)}
    (hA : IsEquivariantFam K L A) : IsEquivariantFam K L fun h => Steenrod.cobd (A h) := by
  refine ⟨fun h g n x y e => ?_, fun h n x e => ?_⟩
  · cases n with
    | zero => rfl
    | succ n =>
      rw [cobd_succ_apply, cobd_succ_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact hA.smul h g n (x.comp j.succAbove) (y.comp j.succAbove) (congrArg (· ∘ j.succAbove) e)
  · cases n with
    | zero => rfl
    | succ n =>
      exact (cobd_succ_apply (A h) n x).trans (Finset.sum_eq_zero fun j _ =>
        hA.zero h n (x.comp j.succAbove) (e.comp _))

theorem isEquivariantFam_square {c : G → Steenrod.Cochains (tupleSet K)}
    (hc : IsEquivariantFam K L c) (T : G) (i : ℕ) : IsEquivariantFam K L (square T c i) :=
  hc.cupWith Steenrod.ndiag i (hc.translate T)

theorem isEquivariantFam_squareHtpy {c v : G → Steenrod.Cochains (tupleSet K)}
    (hc : IsEquivariantFam K L c) (hv : IsEquivariantFam K L v) (T : G) (i : ℕ) :
    IsEquivariantFam K L (squareHtpy T c v i) := by
  have h := fun i => ((hv.cupWith Steenrod.ndiag i (hc.translate T)).add
    (hc.cupWith Steenrod.ndiag i (hv.translate T))).add
      (hv.cupWith Steenrod.ndiag i (hv.translate T).cobd)
  cases i with
  | zero => exact h 0
  | succ i => exact (h (i + 1)).add ((hv.translate T).cupWith Steenrod.ndiag i hv)

variable {θ : W → G} (hθ : ∀ (g : G) w, θ (g • w) = g * θ w)

include hθ in
/-- **The norm of an equivariant family is invariant.** -/
theorem norm_mem {A : G → Steenrod.Cochains (tupleSet K)} (hA : IsEquivariantFam K L A) :
    norm θ A ∈ invariantCochains G K L := by
  refine ⟨fun n g x y e => ?_, fun n x e => hA.zero _ n x e⟩
  change A (θ (y.1 0))⁻¹ n y = A (θ (x.1 0))⁻¹ n x
  rw [hA.smul _ g n x y e, show y.1 0 = g • x.1 0 from congrFun e 0, hθ, mul_inv_rev,
    inv_mul_cancel_right]

include hθ in
/-- `sigma` is invariant; it vanishes on every complex without simplices. -/
theorem sigma_mem {L₀ : PreAbstractSimplicialComplex W}
    (h₀ : ∀ {n : ℕ} {w : Fin (n + 1) → W}, ¬ Spans L₀ w) :
    sigma θ K ∈ invariantCochains G K L₀ := by
  classical
  refine ⟨fun n g x y e => ?_, fun n x h => absurd h h₀⟩
  by_cases hn : n = 1
  · subst hn
    rw [sigma_one, sigma_one]
    have h : ∀ i, θ (y.1 i) = g * θ (x.1 i) := fun i =>
      (congrArg θ (congrFun e i)).trans (hθ g (x.1 i))
    rw [h 0, h 1]
    simp only [mul_right_inj]
  · rw [sigma_ne θ n hn]
    rfl

theorem not_spans_bot {n : ℕ} {w : Fin (n + 1) → W} :
    ¬ Spans (⊥ : PreAbstractSimplicialComplex W) w :=
  fun ⟨_, hs, _⟩ => hs

include hθ in
/-- **The sum of equivariant families is invariant.** -/
theorem tot_mem (m : ℕ) {A : ℕ → G → Steenrod.Cochains (tupleSet K)}
    (hA : ∀ i, IsEquivariantFam K L (A i)) : tot K θ m A ∈ invariantCochains G K L := by
  induction m generalizing A with
  | zero => exact Submodule.zero_mem _
  | succ m ih =>
    rw [tot_succ]
    exact Submodule.add_mem _ (norm_mem hθ (hA 0)) (cupWith_mem _ 0 cupSpans_right
      (sigma_mem hθ not_spans_bot) (ih fun i => hA (i + 1)))

/-! ### The components of a cochain with coinduced coefficients -/

/-- **The components** `c_h` of a cochain with values in `V = (G → ℤ₂)`. -/
def compFam {n : ℕ} (c : cochains K L (twoCoinduced.{u} G) n) (h : G) :
    Steenrod.Cochains (tupleSet K) :=
  Pi.single n fun w : Tuple K n => ((c.1 w : G → fieldCoeff.{0, u} (ZMod 2)) h).down

theorem compFam_self {n : ℕ} (c : cochains K L (twoCoinduced.{u} G) n) (h : G) :
    compFam c h n = fun w : Tuple K n => ((c.1 w : G → fieldCoeff.{0, u} (ZMod 2)) h).down :=
  Pi.single_eq_same _ _

theorem compFam_ne {n : ℕ} (c : cochains K L (twoCoinduced.{u} G) n) (h : G) (m : ℕ)
    (hm : m ≠ n) : compFam c h m = 0 :=
  Pi.single_eq_of_ne hm _

theorem compFam_add {n : ℕ} (c d : cochains K L (twoCoinduced.{u} G) n) (h : G) :
    compFam (c + d) h = compFam c h + compFam d h := by
  funext m
  change _ = compFam c h m + compFam d h m
  by_cases hm : m = n
  · subst hm
    rw [compFam_self, compFam_self, compFam_self]
    rfl
  · rw [compFam_ne _ h m hm, compFam_ne _ h m hm, compFam_ne _ h m hm, add_zero]

theorem isEquivariantFam_compFam {n : ℕ} (c : cochains K L (twoCoinduced.{u} G) n) :
    IsEquivariantFam K L (compFam c) := by
  refine ⟨fun h g m x y e => ?_, fun h m x e => ?_⟩
  · by_cases hm : m = n
    · subst hm
      rw [compFam_self, compFam_self]
      exact congrArg (fun φ : G → fieldCoeff.{0, u} (ZMod 2) => (φ h).down)
        (cochains_smul c g (x := x) (y := y) e)
    · rw [compFam_ne c h m hm, compFam_ne c (h * g) m hm]
      rfl
  · by_cases hm : m = n
    · subst hm
      rw [compFam_self]
      exact congrArg (fun φ : G → fieldCoeff.{0, u} (ZMod 2) => (φ h).down) (cochains_eq_zero c e)
    · rw [compFam_ne c h m hm]
      rfl

theorem cobd_compFam {n : ℕ} (c : cochains K L (twoCoinduced.{u} G) n) (h : G) :
    Steenrod.cobd (compFam c h) = compFam (coboundary K L (twoCoinduced.{u} G) n c) h := by
  funext m
  cases m with
  | zero => exact (compFam_ne _ h 0 (Nat.succ_ne_zero n).symm).symm
  | succ m =>
    refine funext fun (w : Tuple K (m + 1)) => (cobd_succ_apply _ m w).trans ?_
    by_cases hm : m = n
    · subst hm
      rw [compFam_self, compFam_self]
      have hs : ∀ j : Fin (m + 2), (-1 : ZMod 2) ^ (j : ℕ) = 1 := fun j => by
        rw [Steenrod.neg_mod_two, one_pow]
      have e := coboundary_apply (ρ := twoCoinduced.{u} G) c w
      simp only [hs, one_smul] at e
      let π : (G → fieldCoeff.{0, u} (ZMod 2)) →+ ZMod 2 :=
        { toFun := fun φ => (φ h).down
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      exact ((congrArg π e).trans (map_sum π _ _)).symm
    · rw [compFam_ne c h m hm, compFam_ne _ h (m + 1) (by omega)]
      exact Finset.sum_const_zero

theorem cobd_compFam_cocycle {n : ℕ} (c : cocycles K L (twoCoinduced.{u} G) n) (h : G) :
    Steenrod.cobd (compFam c.1 h) = 0 := by
  rw [cobd_compFam, mem_cocycles.1 c.2]
  exact Pi.single_zero (n + 1)

/-! ### Steenrod's map -/

variable (hG : Nat.card G = 2) {T : G} (hT : T ≠ 1)

/-- **Steenrod's cocycle** `∑ᵢ sigmaⁱ ∪ norm(c_h ∪ᵢ c_{Th})`. -/
def steenrodCocycle {n : ℕ} (c : cocycles K L (twoCoinduced.{u} G) n) : invariantCocycles G K L :=
  ⟨tot K θ (n + 1) (square T (compFam c.1)),
    tot_mem hθ _ (isEquivariantFam_square (isEquivariantFam_compFam c.1) T),
    cobd_tot_square θ hG hT (cobd_compFam_cocycle c) (compFam_ne c.1)⟩

/-- **The class of Steenrod's cocycle depends only on the class of `c`.** -/
theorem famClass_steenrodCocycle_congr (N : ℕ) {n : ℕ} {c d : cocycles K L (twoCoinduced.{u} G) n}
    (h : cocycleClass K L (twoCoinduced.{u} G) n c = cocycleClass K L (twoCoinduced.{u} G) n d) :
    famClass.{u} N (steenrodCocycle hθ hG hT c) = famClass N (steenrodCocycle hθ hG hT d) := by
  cases n with
  | zero => rw [cocycleClass_zero_injective h]
  | succ n =>
    have h' : cocycleClass K L (twoCoinduced.{u} G) (n + 1) (c - d) = 0 := by
      exact (LinearMap.map_sub _ c d).trans (sub_eq_zero.2 h)
    obtain ⟨b, hb⟩ := (cocycleClass_succ_eq_zero_iff _).1 h'
    have e : compFam c.1 = fun h => compFam d.1 h + Steenrod.cobd (compFam b h) := by
      funext h
      rw [cobd_compFam, hb, ← compFam_add]
      exact congrArg (compFam · h) (add_sub_cancel d.1 c.1).symm
    refine famClass_eq_of_add (tot_mem hθ (n + 1 + 1) (isEquivariantFam_squareHtpy
      (isEquivariantFam_compFam d.1) (isEquivariantFam_compFam b) T)) ?_
    change tot K θ _ (square T (compFam c.1)) + tot K θ _ (square T (compFam d.1)) = _
    rw [e]
    exact tot_square_add_cobd θ hG hT (cobd_compFam_cocycle d) (compFam_ne d.1)
      fun h m hm => compFam_ne b h m fun e => hm (congrArg (· + 1) e)

/-- **Steenrod's map** `Hⁿ_G(K, L; G → ℤ₂) → Hᴺ_G(K, L; ℤ₂)`. -/
def tupleSteenrod (n N : ℕ) (x : tupleCohomology K L (twoCoinduced.{u} G) n) :
    tupleCohomology K L (twoCoeff.{u} G) N :=
  famClass N (steenrodCocycle hθ hG hT (exists_cocycleClass x).choose)

theorem tupleSteenrod_cocycleClass (N : ℕ) {n : ℕ} (c : cocycles K L (twoCoinduced.{u} G) n) :
    tupleSteenrod hθ hG hT n N (cocycleClass K L (twoCoinduced.{u} G) n c) =
      famClass N (steenrodCocycle hθ hG hT c) :=
  famClass_steenrodCocycle_congr hθ hG hT N (exists_cocycleClass _).choose_spec

end Families

section Pullback

variable {W₁ W₂ : Type u} {G : Type} [Group G] {K₁ : PreAbstractSimplicialComplex W₁}
  {K₂ : PreAbstractSimplicialComplex W₂} {f : W₁ → W₂} (hK : Carries f K₁ K₂) (θ : W₂ → G)

omit [Group G] in
theorem pullC_sigma : Steenrod.pullC (tupleSetMap f hK) (sigma θ K₂) = sigma (θ ∘ f) K₁ := by
  classical
  funext m
  refine funext fun (w : Tuple K₁ m) => ?_
  by_cases hm : m = 1
  · subst hm
    exact (sigma_one θ (⟨f ∘ w.1, hK.spans w.2⟩ : Tuple K₂ 1)).trans (sigma_one (θ ∘ f) w).symm
  · rw [sigma_ne (θ ∘ f) m hm]
    exact congrFun (sigma_ne θ m hm) _

theorem pullC_cup {K L : SSet.{u}} (g : K ⟶ L) (a b : Steenrod.Cochains L) :
    Steenrod.pullC g (Steenrod.cup 0 a b) =
      Steenrod.cup 0 (Steenrod.pullC g a) (Steenrod.pullC g b) :=
  (Steenrod.cupWith_pull g 0 a b).symm

theorem pullC_tot (m : ℕ) (A : ℕ → G → Steenrod.Cochains (tupleSet K₂)) :
    Steenrod.pullC (tupleSetMap f hK) (tot K₂ θ m A) =
      tot K₁ (θ ∘ f) m fun i h => Steenrod.pullC (tupleSetMap f hK) (A i h) := by
  induction m generalizing A with
  | zero => rfl
  | succ m ih =>
    rw [tot_succ, tot_succ, ← ih, ← pullC_sigma hK, ← pullC_cup]
    rfl

theorem pullC_square (T : G) (c : G → Steenrod.Cochains (tupleSet K₂)) (i : ℕ) (h : G) :
    Steenrod.pullC (tupleSetMap f hK) (square T c i h) =
      square T (fun h => Steenrod.pullC (tupleSetMap f hK) (c h)) i h :=
  (Steenrod.cupWith_pull (tupleSetMap f hK) i _ _).symm

/-- For constant `θ = 1` only the first term of the sum remains. -/
theorem tot_one {W : Type u} {K : PreAbstractSimplicialComplex W} {θ : W → G} (hθ : ∀ w, θ w = 1)
    (m : ℕ) (A : ℕ → G → Steenrod.Cochains (tupleSet K)) : tot K θ (m + 1) A = A 0 1 := by
  classical
  have h₁ : sigma θ K = 0 := by
    funext n
    refine funext fun (w : Tuple K n) => ?_
    by_cases hn : n = 1
    · subst hn
      refine (sigma_one θ w).trans ?_
      rw [hθ, hθ, ite_eq_left rfl]
      rfl
    · rw [sigma_ne θ n hn]
      rfl
  have h₂ : norm θ (A 0) = A 0 1 := by
    funext n
    refine funext fun (w : Tuple K n) => ?_
    change A 0 (θ (w.1 0))⁻¹ n w = _
    rw [hθ, inv_one]
  rw [tot_succ, h₁, h₂, Steenrod.cup_zero_left, add_zero]

end Pullback

section Naturality

variable {W₁ W₂ : Type u} {G : Type} [Group G] [MulAction G W₁] [MulAction G W₂]
  {K₁ L₁ : PreAbstractSimplicialComplex W₁} {K₂ L₂ : PreAbstractSimplicialComplex W₂}
  {θ₁ : W₁ → G} (hθ₁ : ∀ (g : G) w, θ₁ (g • w) = g * θ₁ w) {θ₂ : W₂ → G}
  (hθ₂ : ∀ (g : G) w, θ₂ (g • w) = g * θ₂ w) (hG : Nat.card G = 2) {T : G} (hT : T ≠ 1)

/-- **Naturality of Steenrod's map** along equivariant maps `f` of the vertices with
`θ₂ ∘ f = θ₁`. -/
theorem tupleSteenrod_naturality (f : W₁ → W₂)
    (hf : ∀ g w, f (g • w) = MonoidHom.id G g • f w) (hfθ : θ₂ ∘ f = θ₁) (hK : Carries f K₁ K₂)
    (hL : Carries f L₁ L₂)
    (hφ : ∀ g m, LinearMap.id (R := ZMod 2) (twoCoeff.{u} G (MonoidHom.id G g) m) =
      twoCoeff.{u} G g (LinearMap.id (R := ZMod 2) m))
    (hψ : ∀ g m, LinearMap.id (R := ZMod 2) (twoCoinduced.{u} G (MonoidHom.id G g) m) =
      twoCoinduced.{u} G g (LinearMap.id (R := ZMod 2) m)) (n N : ℕ)
    (x : tupleCohomology K₂ L₂ (twoCoinduced.{u} G) n) :
    (tupleCohomologyMap (MonoidHom.id G) f hf hK hL LinearMap.id hφ N).hom
        (tupleSteenrod hθ₂ hG hT n N x) =
      tupleSteenrod hθ₁ hG hT n N
        ((tupleCohomologyMap (MonoidHom.id G) f hf hK hL LinearMap.id hψ n).hom x) := by
  subst hfθ
  obtain ⟨c, rfl⟩ := exists_cocycleClass x
  rw [tupleSteenrod_cocycleClass, tupleCohomologyMap_famClass, tupleCohomologyMap_cocycleClass,
    tupleSteenrod_cocycleClass]
  refine congrArg _ (Subtype.ext ?_)
  refine (pullC_tot hK θ₂ (n + 1) _).trans (congrArg (tot K₁ (θ₂ ∘ f) (n + 1)) ?_)
  funext i h
  refine (pullC_square hK T _ i h).trans (congrArg (fun c => square T c i h) ?_)
  funext g m
  refine funext fun (w : Tuple K₁ m) => ?_
  change compFam c.1 g m (⟨f ∘ w.1, hK.spans w.2⟩ : Tuple K₂ m) = _
  by_cases hm : m = n
  · subst hm
    rw [compFam_self, compFam_self]
    rfl
  · rw [compFam_ne _ g m hm, compFam_ne _ g m hm]
    rfl

/-- The component `c_h`, as a map of coefficients along the inclusion of a trivial group. -/
def evalAt (H : Type) [Group H] (h : G) :
    CoeffHom (1 : H →* G) (twoCoinduced.{u} G) (twoCoeff.{u} H) :=
  ⟨LinearMap.proj h, fun _ φ => congrArg (φ : G → fieldCoeff.{0, u} (ZMod 2)) (mul_one h)⟩

variable {H : Type} [Group H] {W : Type u} [MulAction H W] {K L : PreAbstractSimplicialComplex W}

/-- The class of a component of a cocycle. -/
theorem tupleCohomologyMap_evalAt (h : G) (f : W → W₂)
    (hf : ∀ g w, f (g • w) = (1 : H →* G) g • f w) (hK : Carries f K K₂) (hL : Carries f L L₂)
    {n : ℕ} (c : cocycles K₂ L₂ (twoCoinduced.{u} G) n) (a : invariantCocycles H K L)
    (ha : a.1 = Steenrod.pullC (tupleSetMap f hK) (compFam c.1 h)) :
    (tupleCohomologyMap (1 : H →* G) f hf hK hL (evalAt.{u} H h).toLinearMap
      (evalAt.{u} H h).map_smul' n).hom (cocycleClass K₂ L₂ (twoCoinduced.{u} G) n c) =
        famClass n a := by
  rw [tupleCohomologyMap_cocycleClass, famClass_apply]
  refine congrArg _ (Subtype.ext (Subtype.ext (funext fun w => ULift.ext ?_)))
  change _ = a.1 n w
  rw [ha]
  exact (congrFun (compFam_self c.1 h) (⟨f ∘ w.1, hK.spans w.2⟩ : Tuple K₂ n)).symm

/-- **Steenrod's map on the fibre**: along a map `f` of vertices with `θ₂ ∘ f = 1` and the
inclusion of the trivial group it becomes the product `c₁ ∪ c_T` of the components. -/
theorem tupleSteenrod_fibre (f : W → W₂) (hf : ∀ g w, f (g • w) = (1 : H →* G) g • f w)
    (hfθ : ∀ w, θ₂ (f w) = 1) (hK : Carries f K K₂) (hL : Carries f L L₂)
    (hφ : ∀ g m, LinearMap.id (R := ZMod 2) (twoCoeff.{u} G ((1 : H →* G) g) m) =
      twoCoeff.{u} H g (LinearMap.id (R := ZMod 2) m)) {n N : ℕ} (hN : n + n = N)
    (x : tupleCohomology K₂ L₂ (twoCoinduced.{u} G) n) :
    (tupleCohomologyMap (1 : H →* G) f hf hK hL LinearMap.id hφ N).hom
        (tupleSteenrod hθ₂ hG hT n N x) =
      tupleCohomologyCup (scalarPairing (twoCoeff.{u} H)) cupSpans_left hN
        ((tupleCohomologyMap (1 : H →* G) f hf hK hL (evalAt.{u} H 1).toLinearMap
          (evalAt.{u} H 1).map_smul' n).hom x)
        ((tupleCohomologyMap (1 : H →* G) f hf hK hL (evalAt.{u} H T).toLinearMap
          (evalAt.{u} H T).map_smul' n).hom x) := by
  obtain ⟨c, rfl⟩ := exists_cocycleClass x
  let a : G → invariantCocycles H K L := fun h =>
    ⟨Steenrod.pullC (tupleSetMap f hK) (compFam c.1 h),
      ⟨fun m g y z e => (isEquivariantFam_compFam c.1).smul h 1 m ⟨f ∘ y.1, hK.spans y.2⟩
          ⟨f ∘ z.1, hK.spans z.2⟩ (funext fun i => (congrArg f (congrFun e i)).trans (hf g _))
          |>.trans (congrArg (fun k => compFam c.1 k m _) (mul_one h)),
        fun m y e => (isEquivariantFam_compFam c.1).zero h m ⟨f ∘ y.1, hK.spans y.2⟩ (hL.spans e)⟩,
      by
        change Steenrod.cobd _ = 0
        rw [cobd_pullC, cobd_compFam_cocycle]
        rfl⟩
  rw [tupleSteenrod_cocycleClass, tupleCohomologyMap_famClass,
    tupleCohomologyMap_evalAt 1 f hf hK hL c (a 1) rfl,
    tupleCohomologyMap_evalAt T f hf hK hL c (a T) rfl,
    ← famClass_cup cupSpans_left hN (a 1) (a T) fun m hm => funext fun w =>
      congrFun (compFam_ne c.1 1 m hm) _]
  refine congrArg _ (Subtype.ext ?_)
  refine (pullC_tot hK θ₂ (n + 1) _).trans ((tot_one hfθ n _).trans ?_)
  refine (pullC_square hK T _ 0 1).trans ?_
  change Steenrod.cupWith Steenrod.ndiag 0 _ (Steenrod.pullC _ (compFam c.1 (T * 1))) =
    Steenrod.cup 0 (Steenrod.pullC _ (compFam c.1 1)) (Steenrod.pullC _ (compFam c.1 T))
  rw [mul_one]
  funext k σ
  rw [Steenrod.cup, Steenrod.cupWith, Steenrod.cupWith, Steenrod.isHigherDiagonals_ndiag.zero,
    Steenrod.diag_zero]

end Naturality

section Constant

variable {W : Type u} {G : Type} [Group G] [MulAction G W]
  {K L L₀ : PreAbstractSimplicialComplex W} {θ : W → G} (hθ : ∀ (g : G) w, θ (g • w) = g * θ w)
  (hG : Nat.card G = 2)

/-- The invariant cocycle `sigma`. -/
def sigmaCocycle (h₀ : ∀ {n : ℕ} {w : Fin (n + 1) → W}, ¬ Spans L₀ w) : invariantCocycles G K L₀ :=
  ⟨sigma θ K, sigma_mem hθ h₀, cobd_sigma θ hG⟩

/-- The product with `sigma`, on cocycles. -/
def sigmaCup (h₀ : ∀ {n : ℕ} {w : Fin (n + 1) → W}, ¬ Spans L₀ w) (a : invariantCocycles G K L) :
    invariantCocycles G K L :=
  famCup cupSpans_right (sigmaCocycle hθ hG h₀) a

/-- **The sum** `∑_{i < m} sigmaⁱ ∪ aᵢ` for invariant cocycles `aᵢ`. -/
def constTot (h₀ : ∀ {n : ℕ} {w : Fin (n + 1) → W}, ¬ Spans L₀ w) :
    ℕ → (ℕ → invariantCocycles G K L) → invariantCocycles G K L
  | 0, _ => 0
  | m + 1, a => a 0 + sigmaCup hθ hG h₀ (constTot h₀ m fun i => a (i + 1))

theorem constTot_val (h₀ : ∀ {n : ℕ} {w : Fin (n + 1) → W}, ¬ Spans L₀ w) (m : ℕ)
    (a : ℕ → invariantCocycles G K L) :
    (constTot hθ hG h₀ m a).1 = tot K θ m fun i _ => (a i).1 := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [tot_succ, ← ih]
    rfl

/-- The constants `ℤ₂ → (G → ℤ₂)` on a cocycle. -/
theorem tupleSteenrod_const {T : G} (hT : T ≠ 1)
    (h₀ : ∀ {n : ℕ} {w : Fin (n + 1) → W}, ¬ Spans L₀ w) {n : ℕ} (N : ℕ)
    {a : invariantCocycles G K L} (ha : ∀ m ≠ n, a.1 m = 0) :
    tupleSteenrod hθ hG hT n N ((coeffTupleMap K L (constCoeff G (fieldCoeff.{0, u} (ZMod 2))
      ).toLinearMap (constCoeff G (fieldCoeff.{0, u} (ZMod 2))).map_smul' n).hom (famClass n a)) =
        famClass N (constTot hθ hG h₀ (n + 1) fun i => famSelf i a) := by
  have e := tupleCohomologyMap_cocycleClass (MonoidHom.id G) id (fun _ _ => rfl)
    (Carries.id_of_le (le_refl K)) (Carries.id_of_le (le_refl L))
    (constCoeff G (fieldCoeff.{0, u} (ZMod 2))).toLinearMap
    (constCoeff G (fieldCoeff.{0, u} (ZMod 2))).map_smul' n (cocycleComponent n a)
  refine (congrArg _ e).trans ((tupleSteenrod_cocycleClass hθ hG hT N _).trans ?_)
  refine congrArg _ (Subtype.ext ?_)
  rw [constTot_val]
  refine congrArg (tot K θ (n + 1)) ?_
  funext i h
  have hc : ∀ h, compFam (cocyclesMap (MonoidHom.id G) id (fun _ _ => rfl)
      (Carries.id_of_le (le_refl K)) (Carries.id_of_le (le_refl L))
      (constCoeff G (fieldCoeff.{0, u} (ZMod 2))).toLinearMap
      (constCoeff G (fieldCoeff.{0, u} (ZMod 2))).map_smul' n (cocycleComponent n a)).1 h =
        a.1 := fun h => by
    funext m
    by_cases hm : m = n
    · subst hm
      rw [compFam_self]
      rfl
    · rw [compFam_ne _ h m hm, ha m hm]
  change Steenrod.cupWith _ i (compFam _ h) (compFam _ (T * h)) = Steenrod.cupWith _ i a.1 a.1
  rw [hc, hc]

end Constant

end TopComb.CechBorel
