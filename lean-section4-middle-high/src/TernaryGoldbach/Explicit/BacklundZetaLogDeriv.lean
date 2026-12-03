import TernaryGoldbach.Explicit.BacklundXiCore

open Complex Filter Set
open scoped Topology

namespace TernaryGoldbach.Explicit

theorem logDeriv_zetaF_eq {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv zetaF s = 1 / (s - 1) + logDeriv riemannZeta s := by
  have hev : zetaF =ᶠ[𝓝 s] fun s => (s - 1) * riemannZeta s := by
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht using zetaF_of_ne ht
  have hd : deriv zetaF s = 1 * riemannZeta s + (s - 1) * deriv riemannZeta s := by
    rw [hev.deriv_eq]
    exact ((hasDerivAt_id s).sub_const 1).mul (differentiableAt_riemannZeta hs).hasDerivAt |>.deriv
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 hs
  rw [logDeriv_apply, logDeriv_apply, hd, zetaF_of_ne hs]
  field_simp

end TernaryGoldbach.Explicit
