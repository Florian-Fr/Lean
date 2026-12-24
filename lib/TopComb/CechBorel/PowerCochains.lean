module

public import TopComb.Cohomology.ReducedPower.Cartan
public import TopComb.CechBorel.TupleCup
public import TopComb.CechBorel.GysinCoefficients
public import TopComb.CechBorel.Cup

/-!
# Natural functions of cocycles on equivariant tuple cochains

Let `V` be a simplicial module, for example the cocycles of degree `k` of the standard simplices. A
`CechBorel.TupleFamily G K V` assigns to every tuple `w` of a complex `K` an element of `V`, natural
in the cells and invariant under `G`. A cocycle `c` of the pair `(K, L)` gives such a family
(`CechBorel.cocycleFamily`): the pullback of `c` along `w`.

A function `Θ : V m → ℤ_p` has the values `Θ(r w)` on the tuples `w` of dimension `m`. If `Θ` is a
coboundary of natural functions, then the cochain `w ↦ Θ(r w)` is a coboundary
(`CechBorel.cocycleClass_eq_zero_of_mem_cob` and
`CechBorel.cocycleClass_eq_zero_of_mem_cob_prod`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Finset TopComb.Smith TopComb.ReducedPower

namespace TopComb.CechBorel

universe u

variable {p : ℕ} {W : Type u} {G : Type} [Group G] [MulAction G W]
  {K L L₁ L₂ L₃ : PreAbstractSimplicialComplex W}

variable (G K) in
/-- **Natural invariant families** on the tuples of `K` with values in a simplicial module. -/
structure TupleFamily (V : SimplicialModule (ZMod p)) where
  /-- The value on a tuple. -/
  val : ∀ m, Tuple K m → V.obj m
  comp : ∀ {m n : ℕ} (w : Tuple K n) (f : Cell m n), val m (w.comp f) = V.map f (val n w)
  smul : ∀ {m : ℕ} (g : G) (x y : Tuple K m), y.1 = g • x.1 → val m y = val m x

variable {V V' : SimplicialModule (ZMod p)}

/-- The composite of a family with a natural map. -/
def TupleFamily.map (r : TupleFamily G K V) (s : SimplicialModule.Hom V V') :
    TupleFamily G K V' where
  val m w := s.app m (r.val m w)
  comp w f := by rw [r.comp, s.naturality]
  smul g x y h := by rw [r.smul g x y h]

/-- The pair of two families. -/
def TupleFamily.pair (r : TupleFamily G K V) (r' : TupleFamily G K V') :
    TupleFamily G K (V.prod V') where
  val m w := (r.val m w, r'.val m w)
  comp w f := Prod.ext (r.comp w f) (r'.comp w f)
  smul g x y h := Prod.ext (r.smul g x y h) (r'.smul g x y h)

/-- **The cochain of a function**: `w ↦ Θ(r w)`. -/
def evalCochain (r : TupleFamily G K V) {m : ℕ}
    (Θ : (functions V (CosimplicialModule.unit (ZMod p))).obj m)
    (h : ∀ w : Tuple K m, Spans L w.1 → (Θ (r.val m w) : ZMod p) = 0) :
    cochains K L (trivialCoeff G (Fp.{u} p)) m :=
  ⟨fun w => ULift.up (Θ (r.val m w)),
    fun g x y hxy => congrArg (fun v => ULift.up (Θ v)) (r.smul g x y hxy),
    fun w hw => congrArg ULift.up (h w hw)⟩

/-- The positions of a face as a cell. -/
theorem succAbove_eq_face {m : ℕ} (j : Fin (m + 2)) :
    (j.succAbove : Fin (m + 1) → Fin (m + 2)) = face m j := by
  funext i
  refine Fin.ext ?_
  rw [face_val, Fin.succAbove]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd h₁ h₂
  · exact absurd h₂ h₁
  · rfl

/-- **The coboundary of the cochain of a function** is the cochain of its coboundary. -/
theorem coboundary_evalCochain (r : TupleFamily G K V) {m : ℕ}
    (Θ : (functions V (CosimplicialModule.unit (ZMod p))).obj m)
    (h : ∀ w : Tuple K m, Spans L w.1 → (Θ (r.val m w) : ZMod p) = 0) (w : Tuple K (m + 1)) :
    (coboundary K L (trivialCoeff G (Fp.{u} p)) m (evalCochain r Θ h)).1 w =
      ULift.up ((functions V (CosimplicialModule.unit (ZMod p))).d m Θ (r.val (m + 1) w)) := by
  rw [coboundary_apply, functions_d_apply, ← Fin.sum_univ_eq_sum_range (fun j =>
    (-1 : ZMod p) ^ j • (CosimplicialModule.unit (ZMod p)).map (face m j)
      (Θ (V.map (face m j) (r.val (m + 1) w))))]
  refine ULift.down_injective ?_
  rw [← ULift.moduleEquiv_apply (R := ZMod p), map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul]
  refine congrArg _ ?_
  change Θ (r.val m (w.comp j.succAbove)) = Θ (V.map (face m j) (r.val (m + 1) w))
  rw [← r.comp, succAbove_eq_face]

/-- **Coboundaries of natural functions evaluate to coboundaries**: if the values of a cocycle are
the values of a function `Φ` with `Φ(0) = 0`, and `Φ` is a coboundary of natural functions, then
the class of the cocycle is zero. -/
theorem cocycleClass_eq_zero_of_mem_cob (r : TupleFamily G K V) {m : ℕ}
    {Φ : (functions V (CosimplicialModule.unit (ZMod p))).obj m}
    (hΦ : Φ ∈ (functions V (CosimplicialModule.unit (ZMod p))).cob m)
    (h₀ : (Φ 0 : ZMod p) = 0) (hr : ∀ {n : ℕ} (w : Tuple K n), Spans L w.1 → r.val n w = 0)
    (c : cocycles K L (trivialCoeff G (Fp.{u} p)) m)
    (hc : ∀ w, c.1.1 w = ULift.up (Φ (r.val m w))) :
    cocycleClass K L (trivialCoeff G (Fp.{u} p)) m c = 0 := by
  cases m with
  | zero =>
    rw [CosimplicialModule.mem_cob_zero] at hΦ
    have : c = 0 := Subtype.ext (Subtype.ext (funext fun w => (hc w).trans (by rw [hΦ]; rfl)))
    rw [this, map_zero]
  | succ m =>
    obtain ⟨Θ, rfl⟩ := (CosimplicialModule.mem_cob_succ _).1 hΦ
    refine (cocycleClass_succ_eq_zero_iff c).2
      ⟨evalCochain r (Θ - fun _ => Θ 0) fun w hw => ?_, Subtype.ext (funext fun w => ?_)⟩
    · rw [hr w hw]
      exact sub_self _
    · rw [coboundary_evalCochain, hc, map_sub]
      refine congrArg ULift.up ?_
      have h := functions_d_apply (V := V) (M := CosimplicialModule.unit (ZMod p)) (m := m)
      refine sub_eq_self.2 (Eq.trans ?_ h₀)
      rw [h, h]
      exact sum_congr rfl fun j _ => by rw [map_zero]

/-- The function `Θ` with the values on the axes subtracted. -/
def axisReduced {m : ℕ} (Θ : (functions (V.prod V') (CosimplicialModule.unit (ZMod p))).obj m) :
    (functions (V.prod V') (CosimplicialModule.unit (ZMod p))).obj m :=
  fun x => Θ x - Θ (x.1, 0) - Θ (0, x.2) + Θ (0, 0)

/-- **Coboundaries of natural functions of two variables evaluate to coboundaries**: the version of
`cocycleClass_eq_zero_of_mem_cob` for functions that vanish if one of the variables is zero, and for
a pair `(K, L₃)` with `L₃` contained in `L₁ ∪ L₂`. -/
theorem cocycleClass_eq_zero_of_mem_cob_prod (r : TupleFamily G K V) (r' : TupleFamily G K V')
    {m : ℕ} {Φ : (functions (V.prod V') (CosimplicialModule.unit (ZMod p))).obj m}
    (hΦ : Φ ∈ (functions (V.prod V') (CosimplicialModule.unit (ZMod p))).cob m)
    (h₁ : ∀ x, (Φ (x, 0) : ZMod p) = 0) (h₂ : ∀ y, (Φ (0, y) : ZMod p) = 0)
    (hL : CupSpans L₁ L₂ L₃)
    (hr : ∀ {n : ℕ} (w : Tuple K n), Spans L₁ w.1 → r.val n w = 0)
    (hr' : ∀ {n : ℕ} (w : Tuple K n), Spans L₂ w.1 → r'.val n w = 0)
    (c : cocycles K L₃ (trivialCoeff G (Fp.{u} p)) m)
    (hc : ∀ w, c.1.1 w = ULift.up (Φ (r.val m w, r'.val m w))) :
    cocycleClass K L₃ (trivialCoeff G (Fp.{u} p)) m c = 0 := by
  cases m with
  | zero =>
    rw [CosimplicialModule.mem_cob_zero] at hΦ
    have : c = 0 := Subtype.ext (Subtype.ext (funext fun w => (hc w).trans (by rw [hΦ]; rfl)))
    rw [this, map_zero]
  | succ m =>
    obtain ⟨Θ, rfl⟩ := (CosimplicialModule.mem_cob_succ _).1 hΦ
    refine (cocycleClass_succ_eq_zero_iff c).2
      ⟨evalCochain (r.pair r') (axisReduced Θ) fun w hw => ?_, Subtype.ext (funext fun w => ?_)⟩
    · change (Θ (r.val m w, r'.val m w) - Θ (r.val m w, 0) - Θ (0, r'.val m w) + Θ (0, 0) :
        ZMod p) = 0
      rcases hL hw with h | h
      · rw [hr w h]
        ring
      · rw [hr' w h]
        ring
    · rw [coboundary_evalCochain, hc]
      refine congrArg ULift.up ?_
      change (functions (V.prod V') _).d m (axisReduced Θ) (r.val (m + 1) w, r'.val (m + 1) w) = _
      generalize r.val (m + 1) w = x
      generalize r'.val (m + 1) w = y
      have e : (functions (V.prod V') (CosimplicialModule.unit (ZMod p))).d m (axisReduced Θ)
          (x, y) = ((functions (V.prod V') (CosimplicialModule.unit (ZMod p))).d m Θ (x, y) -
            (functions (V.prod V') (CosimplicialModule.unit (ZMod p))).d m Θ (x, 0) -
              (functions (V.prod V') (CosimplicialModule.unit (ZMod p))).d m Θ (0, y) +
                (functions (V.prod V') (CosimplicialModule.unit (ZMod p))).d m Θ (0, 0) :
                  ZMod p) := by
        have h := functions_d_apply (V := V.prod V') (M := CosimplicialModule.unit (ZMod p))
          (m := m)
        rw [h, h, h, h, h, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        rw [← smul_sub, ← smul_sub, ← smul_add]
        refine congrArg _ ?_
        change (Θ _ - Θ (V.map (face m j) x, 0) - Θ (0, V'.map (face m j) y) + Θ (0, 0) :
          ZMod p) = Θ _ - Θ (V.map (face m j) x, V'.map (face m j) 0) -
            Θ (V.map (face m j) 0, V'.map (face m j) y) +
              Θ (V.map (face m j) 0, V'.map (face m j) 0)
        rw [map_zero, map_zero]
      rw [e, h₁, h₂, h₁, sub_zero, sub_zero, add_zero]

/-! ### The family of a cocycle -/

/-- **The family of a cochain**: the pullbacks of the cochain `c` along the tuples. -/
def cochainFamily {k : ℕ} (c : cochains K L (trivialCoeff G (Fp.{u} p)) k) :
    TupleFamily G K (ReducedPower.cochains (ZMod p) k) where
  val _ w μ := (c.1 (w.comp μ)).down
  comp _ _ := rfl
  smul g x y h := funext fun μ => congrArg ULift.down
    (cochains_smul c g (x := x.comp μ) (y := y.comp μ) (congrArg (· ∘ μ) h))

/-- The pullbacks of a cochain of `(K, L)` along the tuples of `L` vanish. -/
theorem cochainFamily_eq_zero {k : ℕ} (c : cochains K L (trivialCoeff G (Fp.{u} p)) k) {m : ℕ}
    (w : Tuple K m) (h : Spans L w.1) : (cochainFamily c).val m w = 0 :=
  funext fun _ => congrArg ULift.down (cochains_eq_zero c (h.comp _))

/-- The pullback of the coboundary along a tuple. -/
theorem cochainD_cochainFamily {k : ℕ} (c : cochains K L (trivialCoeff G (Fp.{u} p)) k) {m : ℕ}
    (w : Tuple K m) : cochainD (ZMod p) k m ((cochainFamily c).val m w) =
      (cochainFamily (coboundary K L _ k c)).val m w := by
  funext μ
  rw [cochainD_apply]
  change _ = ((coboundary K L _ k c).1 (w.comp μ)).down
  rw [coboundary_apply, ← ULift.moduleEquiv_apply (R := ZMod p), map_sum,
    ← Fin.sum_univ_eq_sum_range (fun j => (-1 : ZMod p) ^ j *
      (cochainFamily c).val m w (μ.comp (face k j)))]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, succAbove_eq_face]
  rfl

/-- **The family of a cocycle**: the pullbacks of the cocycle `c` along the tuples. -/
def cocycleFamily {k : ℕ} (c : cocycles K L (trivialCoeff G (Fp.{u} p)) k) :
    TupleFamily G K (ReducedPower.cocycles (ZMod p) k) where
  val m w := ⟨(cochainFamily c.1).val m w, LinearMap.mem_ker.2 (by
    rw [cochainD_cochainFamily, mem_cocycles.1 c.2]
    rfl)⟩
  comp _ _ := rfl
  smul g x y h := Subtype.ext ((cochainFamily c.1).smul g x y h)

/-- The pullbacks of a cocycle of `(K, L)` along the tuples of `L` vanish. -/
theorem cocycleFamily_eq_zero {k : ℕ} (c : cocycles K L (trivialCoeff G (Fp.{u} p)) k) {m : ℕ}
    (w : Tuple K m) (h : Spans L w.1) : (cocycleFamily c).val m w = 0 :=
  Subtype.ext (cochainFamily_eq_zero c.1 w h)

end TopComb.CechBorel
