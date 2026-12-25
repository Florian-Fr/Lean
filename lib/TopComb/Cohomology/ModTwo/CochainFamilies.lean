module

public import TopComb.Cohomology.DoubleCover.Transfer
public import TopComb.Cohomology.ModTwo.CupProducts
public import TopComb.Cohomology.SteenrodSquares.CochainSquares
public import TopComb.Cohomology.SteenrodSquares.NormalizedDiagonals

@[expose] public section

/-!
# Classes of families of mod-2 cochains

The cup-`i` products of `Cohomology/Steenrod` act on families of cochains `c`, one in each degree
(`Steenrod.Cochains`). This file relates such families on the singular simplicial set of a space `X`
with the cohomology groups `Height.H X n` with coefficients in `𝔽₂`.

* `Height.famClass n c h ∈ Hⁿ(X; 𝔽₂)`: the class of the component of degree `n` of a family `c`
  with `h : δc = 0`;
* `famClass_eq`: families that differ by a coboundary have equal classes;
* `exists_famClass_eq`: every class comes from a family that is concentrated in its degree, and two
  such families with the same class differ by a coboundary (`exists_cobd_of_famClass_eq`);
* `pull_famClass`, `cup_famClass`: pullbacks and cup products.
-/

noncomputable section

namespace TopComb.Height

open CategoryTheory TauCeti MonoidalCategory DoubleCover
open TopComb.Postnikov (pull)
open scoped Simplicial

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The component of degree `n` of a family, as a singular cochain. -/
def famCochain (n : ℕ) (c : Steenrod.Cochains (Sing X)) : (Cx (Sing X)).X n :=
  (valC _ n).symm (c n)

@[simp] theorem valC_famCochain (n : ℕ) (c : Steenrod.Cochains (Sing X)) :
    valC _ n (famCochain n c) = c n := (valC _ n).apply_symm_apply _

theorem d_famCochain (n : ℕ) (c : Steenrod.Cochains (Sing X)) :
    (Cx (Sing X)).d n (n + 1) (famCochain n c) = famCochain (n + 1) (Steenrod.cobd c) := by
  apply cochain_ext
  intro s
  rw [valC_d, valC_famCochain, valC_famCochain]
  rfl

theorem d_famCochain_eq_zero (n : ℕ) {c : Steenrod.Cochains (Sing X)} (h : Steenrod.cobd c = 0) :
    (Cx (Sing X)).d n (n + 1) (famCochain n c) = 0 := by
  rw [d_famCochain, h]
  exact map_zero (valC (Sing X) (n + 1)).symm

/-- The component of degree `n` of a cocycle, as a singular cocycle. -/
def famCycle (n : ℕ) (c : Steenrod.Cochains (Sing X)) (h : Steenrod.cobd c = 0) :
    (Cx (Sing X)).cycles n :=
  (Cx (Sing X)).moduleCatCyclesMk (famCochain n c) (n + 1) (by simp) (d_famCochain_eq_zero n h)

@[simp] theorem iCycles_famCycle (n : ℕ) (c : Steenrod.Cochains (Sing X))
    (h : Steenrod.cobd c = 0) : (Cx (Sing X)).iCycles n (famCycle n c h) = famCochain n c :=
  HomologicalComplex.iCycles_moduleCatCyclesMk ..

/-- **The class of the component of degree `n`** of a family of cochains `c` with `δc = 0`. -/
def famClass (n : ℕ) (c : Steenrod.Cochains (Sing X)) (h : Steenrod.cobd c = 0) : H X n :=
  (Cx (Sing X)).homologyπ n (famCycle n c h)

theorem famClass_congr (n : ℕ) {c c' : Steenrod.Cochains (Sing X)} (e : c n = c' n)
    (h : Steenrod.cobd c = 0) (h' : Steenrod.cobd c' = 0) : famClass n c h = famClass n c' h' := by
  refine congrArg _ (HomologicalComplex.moduleCat_iCycles_injective _ _ ?_)
  rw [iCycles_famCycle, iCycles_famCycle, famCochain, famCochain, e]

theorem famClass_add (n : ℕ) {c c' : Steenrod.Cochains (Sing X)} (h : Steenrod.cobd c = 0)
    (h' : Steenrod.cobd c' = 0) (h'' : Steenrod.cobd (c + c') = 0) :
    famClass n (c + c') h'' = famClass n c h + famClass n c' h' := by
  rw [famClass, famClass, famClass, ← map_add]
  refine congrArg _ (HomologicalComplex.moduleCat_iCycles_injective _ _ ?_)
  rw [map_add, iCycles_famCycle, iCycles_famCycle, iCycles_famCycle]
  exact map_add (valC (Sing X) n).symm _ _

theorem famClass_zero (n : ℕ) {c : Steenrod.Cochains (Sing X)} (e : c n = 0)
    (h : Steenrod.cobd c = 0) : famClass n c h = 0 := by
  have h0 : famCycle n c h = 0 := by
    refine HomologicalComplex.moduleCat_iCycles_injective _ _ ?_
    rw [iCycles_famCycle, map_zero, famCochain, e]
    exact map_zero (valC (Sing X) n).symm
  rw [famClass, h0, map_zero]

theorem famClass_cobd (n : ℕ) {c v : Steenrod.Cochains (Sing X)} (e : c n = Steenrod.cobd v n)
    (h : Steenrod.cobd c = 0) : famClass n c h = 0 := by
  cases n with
  | zero => exact famClass_zero 0 e h
  | succ n =>
    refine ((Cx (Sing X)).moduleCat_homologyπ_eq_zero_iff (m := n) (by simp) _).mpr
      ⟨famCochain n v, ?_⟩
    refine HomologicalComplex.moduleCat_iCycles_injective _ _ ?_
    rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply, iCycles_famCycle, d_famCochain,
      famCochain, famCochain, e]

/-- **Cohomologous families have the same classes.** -/
theorem famClass_eq (n : ℕ) {c c' v : Steenrod.Cochains (Sing X)} (e : c = c' + Steenrod.cobd v)
    (h : Steenrod.cobd c = 0) (h' : Steenrod.cobd c' = 0) :
    famClass n c h = famClass n c' h' := by
  subst e
  rw [famClass_add n h' (Steenrod.cobd_cobd v), famClass_cobd n rfl, add_zero]

/-- A cochain of one degree, as a family. -/
def single (n : ℕ) (u : (Cx (Sing X)).X n) : Steenrod.Cochains (Sing X) := Pi.single n (valC _ n u)

theorem single_self (n : ℕ) (u : (Cx (Sing X)).X n) : single n u n = valC _ n u :=
  Pi.single_eq_same _ _

theorem single_ne {n m : ℕ} (h : m ≠ n) (u : (Cx (Sing X)).X n) : single n u m = 0 :=
  Pi.single_eq_of_ne h _

theorem single_zero (n : ℕ) : single n (0 : (Cx (Sing X)).X n) = 0 :=
  (congrArg _ (map_zero (valC (Sing X) n))).trans (Pi.single_zero _)

theorem famCochain_single (n : ℕ) (u : (Cx (Sing X)).X n) : famCochain n (single n u) = u :=
  cochain_ext fun s => by rw [valC_famCochain, single_self]

theorem cobd_single (n : ℕ) (u : (Cx (Sing X)).X n) :
    Steenrod.cobd (single n u) = single (n + 1) ((Cx (Sing X)).d n (n + 1) u) := by
  funext m
  rcases m with _ | m
  · rw [single_ne (by omega)]
    rfl
  · by_cases h : m = n
    · subst h
      rw [single_self, Steenrod.cobd_succ_apply, single_self]
      exact funext fun s => (valC_d m u s).symm
    · rw [single_ne (by omega), Steenrod.cobd_succ_apply, single_ne h]
      exact funext fun s => Finset.sum_eq_zero fun _ _ => rfl

theorem eq_add_of_famCochain {n : ℕ} {c c' : Steenrod.Cochains (Sing X)} {u : (Cx (Sing X)).X n}
    (h : u + famCochain n c' = famCochain n c) : c n = c' n + valC _ n u := by
  funext s
  have h' := congrArg (fun w => valC (Sing X) n w s) h
  simp only [valC_add, valC_famCochain] at h'
  rw [← h', add_comm]
  rfl

/-- **Every class is the class of a family that is concentrated in its degree.** -/
theorem exists_famClass_eq {n : ℕ} (x : H X n) : ∃ (c : Steenrod.Cochains (Sing X))
    (_ : ∀ m ≠ n, c m = 0) (h : Steenrod.cobd c = 0), famClass n c h = x := by
  obtain ⟨z, rfl⟩ := (Cx (Sing X)).moduleCat_homologyπ_surjective n x
  have hz : (Cx (Sing X)).d n (n + 1) ((Cx (Sing X)).iCycles n z) = 0 := by
    rw [← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
    rfl
  refine ⟨single n ((Cx (Sing X)).iCycles n z), fun m hm => single_ne hm _, ?_, ?_⟩
  · rw [cobd_single, hz, single_zero]
  · refine congrArg _ (HomologicalComplex.moduleCat_iCycles_injective _ _ ?_)
    rw [iCycles_famCycle, famCochain_single]

/-- **Families that are concentrated in the degree `n` and have the same class differ by a
coboundary.** -/
theorem exists_cobd_of_famClass_eq {n : ℕ} {c c' : Steenrod.Cochains (Sing X)}
    (hc : ∀ m ≠ n, c m = 0) (hc' : ∀ m ≠ n, c' m = 0) {h : Steenrod.cobd c = 0}
    {h' : Steenrod.cobd c' = 0} (e : famClass n c h = famClass n c' h') :
    ∃ v, c = c' + Steenrod.cobd v := by
  have e1 := ((Cx (Sing X)).moduleCat_homologyπ_eq_iff rfl _ _).mp e
  obtain ⟨u, hu⟩ := e1
  rw [iCycles_famCycle, iCycles_famCycle] at hu
  have hu' : (Cx (Sing X)).d _ n u + famCochain n c' = famCochain n c := by
    rw [hu, sub_add_cancel]
  cases n with
  | zero =>
    refine ⟨0, funext fun m => ?_⟩
    rw [map_zero, add_zero]
    by_cases hm : m = 0
    · subst hm
      rw [(Cx (Sing X)).shape _ _ (by simp)] at hu'
      refine (eq_add_of_famCochain hu').trans ((congrArg (c' 0 + ·) ?_).trans (add_zero _))
      exact map_zero (valC (Sing X) 0)
    · rw [hc m hm, hc' m hm]
  | succ n =>
    have hp : (ComplexShape.up ℕ).prev (n + 1) = n := by simp
    obtain ⟨u, hu⟩ : ∃ u, (Cx (Sing X)).d n (n + 1) u + famCochain (n + 1) c' =
        famCochain (n + 1) c := by
      revert u
      rw [hp]
      exact fun u _ hu => ⟨u, hu⟩
    refine ⟨single n u, funext fun m => ?_⟩
    rw [cobd_single, Pi.add_apply]
    by_cases hm : m = n + 1
    · subst hm
      rw [single_self]
      exact eq_add_of_famCochain hu
    · rw [hc m hm, hc' m hm, single_ne hm, add_zero]

/-! ### Pullbacks and products -/

/-- The class of a pulled-back family. -/
theorem pull_famClass (f : C(X, Y)) (n : ℕ) {c : Steenrod.Cochains (Sing Y)}
    (h : Steenrod.cobd c = 0) (h' : Steenrod.cobd (Steenrod.pullC (singMap f) c) = 0) :
    pull f R n (famClass n c h) = famClass n (Steenrod.pullC (singMap f) c) h' := by
  refine (ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (mapC (singMap f)) n) (famCycle n c h)).trans ?_
  refine congrArg ((Cx (Sing X)).homologyπ n)
    (HomologicalComplex.moduleCat_iCycles_injective _ _ ?_)
  have hi := HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ n (mapC (singMap f))
    (famCycle n c h)
  rw [iCycles_famCycle] at hi
  refine hi.trans ?_
  rw [iCycles_famCycle]
  apply cochain_ext
  intro s
  rw [valC_mapC, valC_famCochain, valC_famCochain]
  rfl

/-- **The cup product** of the classes of two families that are concentrated in one degree is the
class of their product `∪ = ∪₀`. -/
theorem cup_famClass {q r n : ℕ} (e : q + r = n) {a b : Steenrod.Cochains (Sing X)}
    (ha : ∀ m ≠ q, a m = 0) (h : Steenrod.cobd a = 0)
    (h' : Steenrod.cobd b = 0) (h'' : Steenrod.cobd (Steenrod.cup 0 a b) = 0) :
    cup e (famClass q a h) (famClass r b h') = famClass n (Steenrod.cup 0 a b) h'' := by
  subst e
  refine ((TopCat.of X).singularCup_homologyπ F (λ_ R).inv (λ_ R).hom q r (q + r) rfl
    (famCycle q a h) (famCycle r b h')).trans ?_
  refine congrArg _ (HomologicalComplex.moduleCat_iCycles_injective _ _ ?_)
  apply cochain_ext
  intro s
  rw [TauCeti.ChainComplex.iCycles_cupCycles]
  refine (TopCat.cochainValuesEquiv_cupCochain_alexanderWhitneyDiagonal (TopCat.of X) F
    q r (q + r) rfl _ _ s).trans ?_
  change valC (Sing X) q ((Cx (Sing X)).iCycles q (famCycle q a h)) _ *
    valC (Sing X) r ((Cx (Sing X)).iCycles r (famCycle r b h')) _ = _
  rw [iCycles_famCycle, iCycles_famCycle, iCycles_famCycle]
  rw [valC_famCochain, valC_famCochain, valC_famCochain,
    Steenrod.cup_zero_apply_of_degree ha,
    Steenrod.front_eq_subinterval (show 0 + q ≤ q + r by omega),
    Steenrod.back_eq_subinterval (show q + r ≤ q + r by omega) rfl]

/-! ### Products of the normalized system -/

/-- The defining relation of the normalized higher diagonals. -/
theorem ndiag_rel (i n : ℕ) : Steenrod.D n (Steenrod.ndiag i n) =
    Steenrod.prevSym Steenrod.ndiag i n + Steenrod.prevFace Steenrod.ndiag i n :=
  Steenrod.isHigherDiagonals_ndiag.rel i n

theorem cupWith_ndiag_zero (a b : Steenrod.Cochains (Sing X)) :
    Steenrod.cupWith Steenrod.ndiag 0 a b = Steenrod.cup 0 a b := by
  funext n s
  change Steenrod.pr s a b (Steenrod.ndiag 0 n) = Steenrod.pr s a b (Steenrod.diag 0 n)
  rw [Steenrod.ndiag_zero, Steenrod.diag_zero]

theorem cobd_cup_zero {a b : Steenrod.Cochains (Sing X)} (ha : Steenrod.cobd a = 0)
    (hb : Steenrod.cobd b = 0) : Steenrod.cobd (Steenrod.cup 0 a b) = 0 := by
  rw [Steenrod.cobd_cup, ha, hb, Steenrod.cup_zero_left, Steenrod.cup_zero_right, add_zero]
  exact add_zero _

end TopComb.Height
