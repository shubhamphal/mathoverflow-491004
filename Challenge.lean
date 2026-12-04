module

public import Mathlib.NumberTheory.ModularForms.Discriminant

@[expose] public section

namespace Mathoverflow491004

def upperHalfPlane : Set ℂ :=
  {z : ℂ | 0 < z.im}

noncomputable def moebius (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℂ) : ℂ :=
  ((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ))

def SameOrbit (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    (z w : upperHalfPlane) : Prop :=
  ∃ γ ∈ Γ, moebius γ z.1 = w.1

noncomputable def ramificationIndex (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    (z : ℂ) : ℕ :=
  Nat.card {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ // γ ∈ Γ ∧ moebius γ z = z} / 2

def IsModularFunctionFor (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    (f : ℂ → ℂ) : Prop :=
  MeromorphicOn f upperHalfPlane ∧
    (∀ z ∈ upperHalfPlane, meromorphicOrderAt f z ≠ ⊤) ∧
    (∀ γ ∈ Γ, ∀ z ∈ upperHalfPlane,
      Filter.EventuallyEq (nhdsWithin z {z}ᶜ) (fun w => f (moebius γ w)) f) ∧
    ∀ σ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      ∃ (B : ℝ) (m : ℕ), ∀ z : ℂ, B ≤ z.im →
        ‖f (moebius σ z)‖ ≤ Real.exp (2 * Real.pi * (m : ℝ) * z.im)

def HasNoCuspZerosOrPoles (f : ℂ → ℂ) : Prop :=
  ∀ σ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
    ∃ c : ℂ, c ≠ 0 ∧
      Filter.Tendsto (fun z : ℂ => f (moebius σ z))
        (Filter.comap Complex.im Filter.atTop) (nhds c)

def HasTripleDegreeZeroDivisor (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    (f : ℂ → ℂ) : Prop :=
  ∃ D : Quot (SameOrbit Γ) →₀ ℤ,
    (D.sum fun _ m => m) = 0 ∧
      ∀ z : upperHalfPlane,
        meromorphicOrderAt f z.1 =
          (((3 : ℤ) * (ramificationIndex Γ z.1 : ℤ) * D (Quot.mk (SameOrbit Γ) z) : ℤ) :
            WithTop ℤ)

def IsCubeRootOn (h f : ℂ → ℂ) : Prop :=
  ∀ z ∈ upperHalfPlane,
    Filter.EventuallyEq (nhdsWithin z {z}ᶜ) (fun w => (h w) ^ 3) f

def lowerParabolic (M : ℕ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ModularGroup.S * ModularGroup.T ^ (-(M : ℤ)) * ModularGroup.S⁻¹

def IsParabolicElem (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Prop :=
  γ ≠ 1 ∧ γ ≠ -1 ∧ (γ 0 0 + γ 1 1 = 2 ∨ γ 0 0 + γ 1 1 = -2)

def IsEllipticElem (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Prop :=
  γ 0 0 + γ 1 1 = 0 ∨ γ 0 0 + γ 1 1 = 1 ∨ γ 0 0 + γ 1 1 = -1

def IsNormalIndexThree (Γ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) : Prop :=
  H ≤ Γ ∧ (H.subgroupOf Γ).Normal ∧ H.relIndex Γ = 3

def IsUnramifiedSubgroup (Γ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) : Prop :=
  H ≤ Γ ∧ (-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) ∈ H ∧
    (∀ γ ∈ Γ, IsParabolicElem γ → γ ∈ H) ∧
    ∀ γ ∈ Γ, IsEllipticElem γ → γ ∈ H

def shimuraCubicSubgroup (p : ℕ) : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  { carrier := {γ | γ ∈ CongruenceSubgroup.Gamma0 (3 * p) ∧
      (γ 1 1 : ZMod p) ^ ((p - 1) / 3) = 1}
    one_mem' := ⟨(CongruenceSubgroup.Gamma0 (3 * p)).one_mem,
      (congrArg (· ^ ((p - 1) / 3)) Int.cast_one).trans (one_pow ((p - 1) / 3))⟩
    mul_mem' := fun {a b} ha hb =>
      have h10 : (a 1 0 : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (a 1 0) p).mpr
          (dvd_trans (dvd_mul_left (p : ℤ) 3)
            ((ZMod.intCast_zmod_eq_zero_iff_dvd (a 1 0) (3 * p)).mp
              (CongruenceSubgroup.Gamma0_mem.mp ha.1)))
      have hm11 : (a * b) 1 1 = a 1 0 * b 0 1 + a 1 1 * b 1 1 :=
        Fin.sum_univ_two fun k => a 1 k * b k 1
      have hdd : (((a * b) 1 1 : ℤ) : ZMod p) = (a 1 1 : ZMod p) * (b 1 1 : ZMod p) :=
        ((congrArg (Int.cast : ℤ → ZMod p) hm11).trans
          ((Int.cast_add _ _).trans
            (congrArg₂ (· + ·)
              ((Int.cast_mul _ _).trans ((congrArg (· * _) h10).trans (zero_mul _)))
              (Int.cast_mul _ _)))).trans (zero_add _)
      ⟨(CongruenceSubgroup.Gamma0 (3 * p)).mul_mem ha.1 hb.1,
        (congrArg (· ^ ((p - 1) / 3)) hdd).trans
          ((mul_pow (a 1 1 : ZMod p) (b 1 1 : ZMod p) ((p - 1) / 3)).trans
            ((congrArg₂ (· * ·) ha.2 hb.2).trans (one_mul 1)))⟩
    inv_mem' := fun {a} ha =>
      have h10 : (a 1 0 : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (a 1 0) p).mpr
          (dvd_trans (dvd_mul_left (p : ℤ) 3)
            ((ZMod.intCast_zmod_eq_zero_iff_dvd (a 1 0) (3 * p)).mp
              (CongruenceSubgroup.Gamma0_mem.mp ha.1)))
      have hdet : (a 0 0 : ZMod p) * (a 1 1 : ZMod p) = 1 :=
        ((sub_zero ((a 0 0 : ZMod p) * (a 1 1 : ZMod p))).symm.trans
          (congrArg₂ (· - ·) (Int.cast_mul _ _).symm
            ((mul_zero (a 0 1 : ZMod p)).symm.trans
              ((congrArg ((a 0 1 : ZMod p) * ·) h10.symm).trans
                (Int.cast_mul _ _).symm)))).trans
          ((Int.cast_sub _ _).symm.trans
            ((congrArg (Int.cast : ℤ → ZMod p) ((Matrix.det_fin_two a.1).symm.trans a.2)).trans
              Int.cast_one))
      have hinv11 : a⁻¹ 1 1 = a 0 0 :=
        congr_fun (congr_fun (Matrix.adjugate_fin_two a.1) 1) 1
      ⟨(CongruenceSubgroup.Gamma0 (3 * p)).inv_mem ha.1,
        (congrArg (fun x : ℤ => (x : ZMod p) ^ ((p - 1) / 3)) hinv11).trans
          ((mul_one ((a 0 0 : ZMod p) ^ ((p - 1) / 3))).symm.trans
            ((congrArg (_ * ·) ha.2.symm).trans
              ((mul_pow (a 0 0 : ZMod p) (a 1 1 : ZMod p) ((p - 1) / 3)).symm.trans
                ((congrArg (· ^ ((p - 1) / 3)) hdet).trans (one_pow ((p - 1) / 3))))))⟩ }

def modularGenus3p (p : ℕ) : ℕ :=
  if p % 3 = 2 then (p - 2) / 3 else (p - 4) / 3

noncomputable def cuspUnit6 (z : ℂ) : ℂ :=
  ModularForm.eta z ^ 4 * ModularForm.eta ((6 : ℂ) * z) ^ 8 /
    (ModularForm.eta ((2 : ℂ) * z) ^ 8 * ModularForm.eta ((3 : ℂ) * z) ^ 4)

noncomputable def etaQuotB21 (z : ℂ) : ℂ :=
  ModularForm.eta z * ModularForm.eta ((3 : ℂ) * z) /
    (ModularForm.eta ((7 : ℂ) * z) * ModularForm.eta ((21 : ℂ) * z))

noncomputable def etaQuotC21 (z : ℂ) : ℂ :=
  (ModularForm.eta ((3 : ℂ) * z) * ModularForm.eta ((7 : ℂ) * z) /
    (ModularForm.eta z * ModularForm.eta ((21 : ℂ) * z))) ^ 2

noncomputable def weierstrassX21 (z : ℂ) : ℂ :=
  etaQuotB21 z * etaQuotC21 z - 2

noncomputable def weierstrassY21 (z : ℂ) : ℂ :=
  (etaQuotB21 z * etaQuotC21 z - 1) * etaQuotB21 z + etaQuotB21 z * etaQuotC21 z + 1

def threeDivPoly21 (x : ℝ) : ℝ :=
  3 * x ^ 4 + x ^ 3 - 24 * x ^ 2 - 12 * x - 17

noncomputable def torsionX21 : ℝ :=
  sInf {x : ℝ | 2 ≤ x ∧ x ≤ 3 ∧ 0 ≤ threeDivPoly21 x}

noncomputable def torsionY21 : ℝ :=
  (-torsionX21 + Real.sqrt (torsionX21 ^ 2 + 4 * (torsionX21 ^ 3 - 4 * torsionX21 - 1))) / 2

noncomputable def torsionSlope21 : ℝ :=
  (3 * torsionX21 ^ 2 - 4 - torsionY21) / (2 * torsionY21 + torsionX21)

noncomputable def inflectionLine21 (z : ℂ) : ℂ :=
  weierstrassY21 z - (torsionY21 : ℂ) -
    (torsionSlope21 : ℂ) * (weierstrassX21 z - (torsionX21 : ℂ))

noncomputable def counterexample21 (z : ℂ) : ℂ :=
  (weierstrassX21 z - (torsionX21 : ℂ)) ^ 3 / inflectionLine21 z ^ 2

section
open CongruenceSubgroup

theorem exists_meromorphic_cubeRoot {f : ℂ → ℂ}
    (hf : MeromorphicOn f upperHalfPlane) (hne : ∀ z ∈ upperHalfPlane, meromorphicOrderAt f z ≠ ⊤)
    (hord : ∀ z ∈ upperHalfPlane, ∃ m : ℤ, meromorphicOrderAt f z = ((3 * m : ℤ) : WithTop ℤ)) :
    ∃ h : ℂ → ℂ, MeromorphicOn h upperHalfPlane ∧
      (∀ z ∈ upperHalfPlane, meromorphicOrderAt h z ≠ ⊤) ∧
      (∀ z ∈ upperHalfPlane, 0 ≤ meromorphicOrderAt h z → AnalyticAt ℂ h z) ∧ IsCubeRootOn h f := by
  sorry

theorem exists_unramified_normal_cubeRoot_subgroup
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)}
    (hneg : (-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) ∈ Γ)
    (hno_tr0 : ∀ γ ∈ Γ, γ 0 0 + γ 1 1 ≠ 0)
    {f : ℂ → ℂ}
    (hmod : IsModularFunctionFor Γ f)
    (hcusp : HasNoCuspZerosOrPoles f)
    (hdiv : HasTripleDegreeZeroDivisor Γ f) :
    ∃ (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (h : ℂ → ℂ), IsCubeRootOn h f ∧
      IsUnramifiedSubgroup Γ H ∧ (H.subgroupOf Γ).Normal ∧ (H = Γ ∨ H.relIndex Γ = 3) ∧
      IsModularFunctionFor H h ∧ HasNoCuspZerosOrPoles h ∧
      ∀ (Γ' : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (h' : ℂ → ℂ),
        IsModularFunctionFor Γ' h' → IsCubeRootOn h' f → Γ' ⊓ Γ ≤ H := by
  sorry

theorem parabolic_whitehead_generation {M N : ℕ} (hM : Squarefree M) (hM0 : M ≠ 0) (hN0 : N ≠ 0) :
    CongruenceSubgroup.Gamma1 M ≤
      Subgroup.closure
        ({ModularGroup.T, lowerParabolic M} : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)) ⊔
        (CongruenceSubgroup.Gamma N ⊓ CongruenceSubgroup.Gamma0 M) := by
  sorry

theorem shimuraCubicSubgroup_properties {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1) :
    IsNormalIndexThree (CongruenceSubgroup.Gamma0 (3 * p)) (shimuraCubicSubgroup p) ∧
      CongruenceSubgroup.IsCongruenceSubgroup (shimuraCubicSubgroup p) ∧
      ¬CongruenceSubgroup.Gamma0 (9 * p) ≤ shimuraCubicSubgroup p := by
  sorry

theorem isUnramified_shimuraCubicSubgroup_iff {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1) :
    IsUnramifiedSubgroup (CongruenceSubgroup.Gamma0 (3 * p)) (shimuraCubicSubgroup p) ↔
      p % 9 = 1 := by
  sorry

theorem congruence_unramified_classification {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    {H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)}
    (hnorm : IsNormalIndexThree (CongruenceSubgroup.Gamma0 (3 * p)) H)
    (hunr : IsUnramifiedSubgroup (CongruenceSubgroup.Gamma0 (3 * p)) H)
    (hcong : CongruenceSubgroup.IsCongruenceSubgroup H) :
    p % 9 = 1 ∧ H = shimuraCubicSubgroup p := by
  sorry

theorem cubeRoot_congruence_trichotomy {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) {f : ℂ → ℂ}
    (hmod : IsModularFunctionFor (CongruenceSubgroup.Gamma0 (3 * p)) f)
    (hcusp : HasNoCuspZerosOrPoles f)
    (hdiv : HasTripleDegreeZeroDivisor (CongruenceSubgroup.Gamma0 (3 * p)) f) :
    (∃ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (h : ℂ → ℂ),
        CongruenceSubgroup.IsCongruenceSubgroup Γ ∧ IsModularFunctionFor Γ h ∧ IsCubeRootOn h f) ↔
      if p % 9 = 1 then
        ∃ h : ℂ → ℂ, IsModularFunctionFor (shimuraCubicSubgroup p) h ∧
          HasNoCuspZerosOrPoles h ∧ IsCubeRootOn h f
      else
        ∃ h : ℂ → ℂ, IsModularFunctionFor (CongruenceSubgroup.Gamma0 (3 * p)) h ∧
          HasNoCuspZerosOrPoles h ∧ IsCubeRootOn h f := by
  sorry

theorem cubeRoot_gamma0_9p_iff_gamma0_3p {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) {f : ℂ → ℂ}
    (hmod : IsModularFunctionFor (CongruenceSubgroup.Gamma0 (3 * p)) f)
    (hcusp : HasNoCuspZerosOrPoles f)
    (hdiv : HasTripleDegreeZeroDivisor (CongruenceSubgroup.Gamma0 (3 * p)) f) :
    (∃ h : ℂ → ℂ, IsModularFunctionFor (CongruenceSubgroup.Gamma0 (9 * p)) h ∧ IsCubeRootOn h f) ↔
      ∃ h : ℂ → ℂ, IsModularFunctionFor (CongruenceSubgroup.Gamma0 (3 * p)) h ∧
        HasNoCuspZerosOrPoles h ∧ IsCubeRootOn h f := by
  sorry

theorem card_congruence_normal_index3 {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    Nat.card {H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) //
      IsNormalIndexThree (CongruenceSubgroup.Gamma0 (3 * p)) H ∧
        CongruenceSubgroup.IsCongruenceSubgroup H} =
      if p % 3 = 2 then 4 else 13 := by
  sorry

theorem card_congruence_unramified_normal_index3 {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    Nat.card {H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) //
      IsNormalIndexThree (CongruenceSubgroup.Gamma0 (3 * p)) H ∧
        IsUnramifiedSubgroup (CongruenceSubgroup.Gamma0 (3 * p)) H ∧
        CongruenceSubgroup.IsCongruenceSubgroup H} =
      if p % 9 = 1 then 1 else 0 := by
  sorry

theorem gamma0_9p_normal_index3 {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    IsNormalIndexThree (CongruenceSubgroup.Gamma0 (3 * p)) (CongruenceSubgroup.Gamma0 (9 * p)) ∧
      CongruenceSubgroup.IsCongruenceSubgroup (CongruenceSubgroup.Gamma0 (9 * p)) := by
  sorry

theorem card_normal_index3 {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    Nat.card {H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) //
      IsNormalIndexThree (CongruenceSubgroup.Gamma0 (3 * p)) H} =
      if p % 3 = 2 then (3 ^ ((2 * p + 5) / 3) - 1) / 2
      else (3 ^ ((2 * p + 7) / 3) - 1) / 2 := by
  sorry

theorem card_noncongruence_normal_index3 {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    Nat.card {H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) //
      IsNormalIndexThree (CongruenceSubgroup.Gamma0 (3 * p)) H ∧
        ¬CongruenceSubgroup.IsCongruenceSubgroup H} =
      (if p % 3 = 2 then (3 ^ ((2 * p + 5) / 3) - 1) / 2 else (3 ^ ((2 * p + 7) / 3) - 1) / 2) -
      (if p % 3 = 2 then 4 else 13) := by
  sorry

theorem exists_noncongruence_normal_index3 {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    ∃ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ),
      IsNormalIndexThree (CongruenceSubgroup.Gamma0 (3 * p)) H ∧
        ¬CongruenceSubgroup.IsCongruenceSubgroup H := by
  sorry

theorem card_unramified_normal_index3 {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    Nat.card {H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) //
      IsNormalIndexThree (CongruenceSubgroup.Gamma0 (3 * p)) H ∧
        IsUnramifiedSubgroup (CongruenceSubgroup.Gamma0 (3 * p)) H} =
      (3 ^ (2 * modularGenus3p p) - 1) / 2 := by
  sorry

theorem card_noncongruence_unramified_normal_index3 {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    Nat.card {H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) //
      IsNormalIndexThree (CongruenceSubgroup.Gamma0 (3 * p)) H ∧
        IsUnramifiedSubgroup (CongruenceSubgroup.Gamma0 (3 * p)) H ∧
        ¬CongruenceSubgroup.IsCongruenceSubgroup H} =
      (3 ^ (2 * modularGenus3p p) - 1) / 2 - (if p % 9 = 1 then 1 else 0) := by
  sorry

theorem four_le_card_noncongruence_unramified_normal_index3 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    4 ≤ Nat.card {H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) //
      IsNormalIndexThree (CongruenceSubgroup.Gamma0 (3 * p)) H ∧
        IsUnramifiedSubgroup (CongruenceSubgroup.Gamma0 (3 * p)) H ∧
        ¬CongruenceSubgroup.IsCongruenceSubgroup H} := by
  sorry

theorem not_forall_index3_congruence :
    ¬ ∀ (p : ℕ), p.Prime → p ≠ 3 →
      ∀ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ), H ≤ CongruenceSubgroup.Gamma0 (3 * p) →
        H.relIndex (CongruenceSubgroup.Gamma0 (3 * p)) = 3 →
        CongruenceSubgroup.IsCongruenceSubgroup H := by
  sorry

theorem modularGenus3p_eq_zero_iff {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    modularGenus3p p = 0 ↔ p = 2 := by
  sorry

theorem weierstrass_equation_21 {z : ℂ} (hz : z ∈ upperHalfPlane) :
    etaQuotB21 z ^ 2 * etaQuotC21 z - etaQuotB21 z * etaQuotC21 z ^ 2 +
        3 * etaQuotB21 z * etaQuotC21 z - etaQuotB21 z + 7 * etaQuotC21 z = 0 ∧
      weierstrassY21 z ^ 2 + weierstrassX21 z * weierstrassY21 z =
        weierstrassX21 z ^ 3 - 4 * weierstrassX21 z - 1 := by
  sorry

theorem torsion21_properties :
    299 / 100 < torsionX21 ∧ torsionX21 < 3 ∧ threeDivPoly21 torsionX21 = 0 ∧
      (∀ x ∈ Set.Icc (2 : ℝ) 3, threeDivPoly21 x = 0 → x = torsionX21) ∧
      5 / 2 < torsionY21 ∧ 0 < 2 * torsionY21 + torsionX21 ∧
      torsionY21 ^ 2 + torsionX21 * torsionY21 = torsionX21 ^ 3 - 4 * torsionX21 - 1 ∧
      torsionSlope21 ^ 2 + torsionSlope21 = 3 * torsionX21 ∧
      ∀ (x y : ℂ), y ^ 2 + x * y = x ^ 3 - 4 * x - 1 →
        (y - torsionY21 - torsionSlope21 * (x - torsionX21)) *
          ((y - torsionY21 - torsionSlope21 * (x - torsionX21)) +
            ↑(2 * torsionY21 + torsionX21) + ↑(2 * torsionSlope21 + 1) * (x - torsionX21)) =
          (x - torsionX21) ^ 3 := by
  sorry

theorem cubeRoot_modular_on_X0_6 {f : ℂ → ℂ}
    (hmod : IsModularFunctionFor (CongruenceSubgroup.Gamma0 (3 * 2)) f)
    (hcusp : HasNoCuspZerosOrPoles f)
    (hdiv : HasTripleDegreeZeroDivisor (CongruenceSubgroup.Gamma0 (3 * 2)) f) :
    ∃ h : ℂ → ℂ, IsModularFunctionFor (CongruenceSubgroup.Gamma0 (3 * 2)) h ∧
      HasNoCuspZerosOrPoles h ∧ IsCubeRootOn h f := by
  sorry

theorem exists_cuspUnit6_noncongruence_cubeRoot :
    IsModularFunctionFor (CongruenceSubgroup.Gamma0 6) cuspUnit6 ∧
      (∃ (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (h : ℂ → ℂ),
        IsNormalIndexThree (CongruenceSubgroup.Gamma0 6) H ∧
          ¬ CongruenceSubgroup.IsCongruenceSubgroup H ∧
          IsModularFunctionFor H h ∧ IsCubeRootOn h cuspUnit6) ∧
      ¬ ∃ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (h : ℂ → ℂ),
        CongruenceSubgroup.IsCongruenceSubgroup Γ ∧
          IsModularFunctionFor Γ h ∧ IsCubeRootOn h cuspUnit6 := by
  sorry

theorem counterexample21_disproof :
    IsModularFunctionFor (CongruenceSubgroup.Gamma0 (3 * 7)) counterexample21 ∧
      HasNoCuspZerosOrPoles counterexample21 ∧
      HasTripleDegreeZeroDivisor (CongruenceSubgroup.Gamma0 (3 * 7)) counterexample21 ∧
      (∃ (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (h : ℂ → ℂ),
        IsNormalIndexThree (CongruenceSubgroup.Gamma0 (3 * 7)) H ∧
          IsUnramifiedSubgroup (CongruenceSubgroup.Gamma0 (3 * 7)) H ∧
          ¬ CongruenceSubgroup.IsCongruenceSubgroup H ∧
          IsModularFunctionFor H h ∧ HasNoCuspZerosOrPoles h ∧ IsCubeRootOn h counterexample21) ∧
      ¬ ∃ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (h : ℂ → ℂ),
        CongruenceSubgroup.IsCongruenceSubgroup Γ ∧
          IsModularFunctionFor Γ h ∧ IsCubeRootOn h counterexample21 := by
  sorry

theorem not_forall_cubeRoot_congruence :
    ¬ ∀ p : ℕ, p.Prime → p ≠ 3 →
      ∀ f : ℂ → ℂ, IsModularFunctionFor (CongruenceSubgroup.Gamma0 (3 * p)) f →
        HasNoCuspZerosOrPoles f → HasTripleDegreeZeroDivisor (CongruenceSubgroup.Gamma0 (3 * p)) f →
          ∃ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (h : ℂ → ℂ),
            CongruenceSubgroup.IsCongruenceSubgroup Γ ∧ IsModularFunctionFor Γ h ∧
              ∀ z ∈ upperHalfPlane,
                Filter.EventuallyEq (nhdsWithin z {z}ᶜ) (fun w => (h w) ^ 3) f := by
  sorry

end

end Mathoverflow491004

end
