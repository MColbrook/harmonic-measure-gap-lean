module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Find

@[expose] public section


/-! A genuinely constructed monotone slow scale. From T_n>=0 with T_n->0 and
w_n->infinity, choose L_n increasing to infinity with L_n^q T_n->0,
w_n/L_n^q->infinity and log L_n/n->0. No slow-scale existence is assumed. -/
noncomputable section
open Filter Set Function
open scoped Topology
namespace HarmonicMeasure.Potential

def slowIndex (N : ℕ → ℕ) (n : ℕ) : ℕ := Nat.findGreatest (fun k => N k≤n) n

theorem slowIndex_monotone (N : ℕ → ℕ) : Monotone (slowIndex N) := by
  intro n m hnm
  exact Nat.findGreatest_mono (fun k hk => hk.trans hnm) hnm

theorem slowIndex_tendsto (N : ℕ → ℕ) : Tendsto (slowIndex N) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (max k (N k))] with n hn
  exact Nat.le_findGreatest ((le_max_left k (N k)).trans hn) ((le_max_right k (N k)).trans hn)

theorem slowIndex_threshold (N : ℕ → ℕ) (n : ℕ) (hn : N 0≤n) : N (slowIndex N n)≤n :=
  Nat.findGreatest_spec (P := fun k => N k≤n) (Nat.zero_le n) hn

theorem exists_monotone_slow_scales (q : ℕ) (hq : 0<q) (T w : ℕ → ℝ)
    (hT0 : ∀ n,0≤T n) (hT : Tendsto T atTop (𝓝 0)) (hw : Tendsto w atTop atTop) :
    ∃ L : ℕ → ℝ,(∀ n,1≤L n) ∧ Monotone L ∧ Tendsto L atTop atTop ∧
      Tendsto (fun n => (L n)^q*T n) atTop (𝓝 0) ∧
      Tendsto (fun n => w n/(L n)^q) atTop atTop ∧
      Tendsto (fun n => Real.log (L n)/(n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n => (Real.log (L n)/Real.log 2)/(n : ℝ)) atTop (𝓝 0) := by
  have hthreshold (k : ℕ) : ∃ n₀ : ℕ,(k+1)^2≤n₀ ∧ ∀ n≥n₀,
      T n≤1/((k : ℝ)+1)^(2*q) ∧ ((k : ℝ)+1)^(2*q)≤w n := by
    have heps : 0<(1 : ℝ)/((k : ℝ)+1)^(2*q) := by positivity
    obtain ⟨nT,hnT⟩ := eventually_atTop.mp (hT.eventually (gt_mem_nhds heps))
    obtain ⟨nw,hnw⟩ := eventually_atTop.mp (hw.eventually (eventually_ge_atTop (((k : ℝ)+1)^(2*q))))
    refine ⟨max ((k+1)^2) (max nT nw),le_max_left _ _,?_⟩
    intro n hn
    exact ⟨(hnT n ((le_max_left nT nw).trans ((le_max_right _ _).trans hn))).le,
      hnw n ((le_max_right nT nw).trans ((le_max_right _ _).trans hn))⟩
  choose N hN using hthreshold
  let j : ℕ → ℕ := slowIndex N
  let L : ℕ → ℝ := fun n => (j n : ℝ)+1
  have hL1 (n : ℕ) : 1≤L n := by dsimp [L];exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hLpos (n : ℕ) : 0<L n := lt_of_lt_of_le zero_lt_one (hL1 n)
  have hLm : Monotone L := by
    intro n m hnm
    dsimp [L]
    exact_mod_cast Nat.add_le_add_right (slowIndex_monotone N hnm) 1
  have hj : Tendsto (fun n => (j n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (slowIndex_tendsto N)
  have hL : Tendsto L atTop atTop := by
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [hj.eventually (eventually_ge_atTop M)] with n hn
    dsimp [L]
    linarith
  have hLq : Tendsto (fun n => (L n)^q) atTop atTop := (tendsto_pow_atTop hq.ne').comp hL
  have hInvq : Tendsto (fun n => 1/(L n)^q) atTop (𝓝 0) := hLq.const_div_atTop 1
  have hcontrols : ∀ᶠ n in atTop,(L n)^2≤(n : ℝ) ∧
      (L n)^q*T n≤1/(L n)^q ∧ (L n)^q≤w n/(L n)^q := by
    filter_upwards [eventually_ge_atTop (N 0)] with n hn0
    have hn : N (j n)≤n := slowIndex_threshold N n hn0
    have hsNat : (j n+1)^2≤n := (hN (j n)).1.trans hn
    have hs : (L n)^2≤(n : ℝ) := by dsimp [L];exact_mod_cast hsNat
    have hTn := ((hN (j n)).2 n hn).1
    have hwn := ((hN (j n)).2 n hn).2
    change T n≤1/(L n)^(2*q) at hTn
    change (L n)^(2*q)≤w n at hwn
    rw [two_mul q,pow_add] at hTn hwn
    have hp : 0<(L n)^q := pow_pos (hLpos n) q
    refine ⟨hs,?_,(le_div_iff₀ hp).mpr hwn⟩
    calc
      (L n)^q*T n≤(L n)^q*(1/((L n)^q*(L n)^q)) :=
        mul_le_mul_of_nonneg_left hTn hp.le
      _ = 1/(L n)^q := by field_simp [hp.ne']
  have hprod : Tendsto (fun n => (L n)^q*T n) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun n => mul_nonneg (pow_nonneg (hLpos n).le q) (hT0 n)))
      (hcontrols.mono (fun _ hn => hn.2.1)) hInvq
  have hquot : Tendsto (fun n => w n/(L n)^q) atTop atTop := by
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [hLq.eventually (eventually_ge_atTop M),hcontrols] with n hn hc
    exact hn.trans hc.2.2
  have hlogBound : ∀ᶠ n in atTop,0≤Real.log (L n)/(n : ℝ) ∧
      Real.log (L n)/(n : ℝ)≤1/L n := hcontrols.mono (fun n hc => by
    have hn : 0<(n : ℝ) := (pow_pos (hLpos n) 2).trans_le hc.1
    have hlog : Real.log (L n)≤L n := by linarith [Real.log_le_sub_one_of_pos (hLpos n)]
    refine ⟨div_nonneg (Real.log_nonneg (hL1 n)) hn.le,?_⟩
    apply (div_le_div_iff₀ hn (hLpos n)).mpr
    have hh := mul_le_mul_of_nonneg_right hlog (hLpos n).le
    nlinarith [hc.1])
  have hlog : Tendsto (fun n => Real.log (L n)/(n : ℝ)) atTop (𝓝 0) :=
    squeeze_zero' (hlogBound.mono (fun _ h => h.1)) (hlogBound.mono (fun _ h => h.2))
      (hL.const_div_atTop 1)
  have hbaseTwo : Tendsto (fun n => (Real.log (L n)/Real.log 2)/(n : ℝ)) atTop (𝓝 0) := by
    have heq : (fun n => (Real.log (L n)/Real.log 2)/(n : ℝ))=
        (fun n => (Real.log (L n)/(n : ℝ))/Real.log 2) := by funext n;ring
    rw [heq]
    simpa only [zero_div] using hlog.div_const (Real.log 2)
  exact ⟨L,hL1,hLm,hL,hprod,hquot,hlog,hbaseTwo⟩

end HarmonicMeasure.Potential
