"""Apply the original export audit and check four more exact theorem types."""
import runpy
audit = runpy.run_path("checks/export-audit.py")
signature = audit['signature']
signature("ZCNF.zc_record_comparison","ZF.Factor.PowerComparison")
signature("ZCNF.zc_internal_basis","ZF.Bridge.Basis")
signature("ZCNF.zc_successor","ZF.Code.Finite.HeightInduction")
signature("ZCNF.zc_no_refutation","ZF.Code.Finite.NoRefutation")
