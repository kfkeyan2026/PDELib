"""Independent exact checks of the PDE, flux, spectral and Robin normalizations.

Run with Python 3 and SymPy. This script does not elaborate Lean.
"""
import json
import sympy as s

r, a, R = s.symbols('r a R', positive=True)
t = s.symbols('t', real=True)
pi = s.pi
checks = {}

def verify(name, actual, expected=0):
    residual = s.simplify(s.trigsimp(actual - expected))
    if residual != 0:
        raise AssertionError((name, residual))
    checks[name] = str(actual)

u = 2*s.log((1+a)/(a+r**2))
load = 8*a/(1+a)**2
force = 8*a/(a+r**2)**2
verify("disk.strong_equation", -s.diff(u,r,2)-s.diff(u,r)/r, load*s.exp(u))
verify("disk.zero_trace",u.subs(r,1))
verify("disk.force",load*s.exp(u),force)
mass = 8*pi*R**2/(a+R**2)
verify("disk.mass",s.integrate(2*pi*r*force,(r,0,R)),mass)
verify("disk.mass_limit",s.limit(mass,a,0),8*pi)
second = 8*pi*a*(s.log((a+R**2)/a)+a/(a+R**2)-1)
verify("disk.quadratic_test",s.integrate(2*pi*r**3*force,(r,0,R)),second)
verify("disk.quadratic_test_limit",s.limit(second,a,0),0)

# Cartesian, translated disk, independent of radial-coordinate proof.
X, Y = s.symbols("X Y", real=True)
CX, CY, RR = s.Rational(3,5), -s.Rational(4,5), s.Rational(7,3)
dist2 = (X-CX)**2 + (Y-CY)**2
translated = 2*s.log((RR**2+a)/(dist2+a))
translated_load = 8*a/(RR**2+a)**2
verify("disk.translated_equation",-s.diff(translated,X,2)-s.diff(translated,Y,2),translated_load*s.exp(translated))
verify("disk.translated_boundary",translated.subs({X:CX+RR,Y:CY}))
verify("disk.translated_odd_test_decomposition",
       s.integrate((CX+r*s.cos(t)),(t,-pi,pi)),2*pi*CX)
verify("disk.translated_asymmetric_test_limit",
       s.limit(CX*mass.subs(R,RR),a,0),s.Rational(24,5)*pi)

U, V, alpha, beta = s.symbols('U V alpha beta',real=True)
row1, row2=(1-alpha)*U+alpha*V,beta*U+(1-beta)*V
verify("system.row_difference",row1-row2, (1-alpha-beta)*(U-V))
verify("system.balance", (row1-row2).subs({alpha:s.Rational(1,4),beta:s.Rational(3,4)}))
for name,row in [("u",row1),("v",row2)]:
    verify("system.asymmetric_disk_pde."+name,
           -s.diff(u,r,2)-s.diff(u,r)/r-load*row.subs(
               {alpha:s.Rational(3,4), beta:s.Rational(2,3), U:s.exp(u), V:s.exp(u)}))
verify("system.decoupled_same_load",load,load.subs(a,1/a))
checks["system.decoupled_non_synchronization_example"] = {
    "a": "1/4","a_inverse":"4","load":"32/25",
    "difference_at_origin":"2 log(4)","zero_trace_for_both": True}
verify("system.decoupled_centre_difference",u.subs({a:s.Rational(1,4),r:0})-u.subs({a:4,r:0}),2*s.log(4))

m,n,A,B=s.symbols('m n A B',real=True)
h=r*s.cos(t)+A*r**2
k=2*r*s.cos(t)+B*r**2
f=-m*s.log(r)/(2*pi)+h
g=-n*s.log(r)/(2*pi)+k
density=r**2*s.diff(f,r)*s.diff(g,r)-s.diff(f,t)*s.diff(g,t)
value=s.integrate(s.expand_trig(density),(t,-pi,pi))
verify('pole.flux_at_positive_radius',value,m*n/(2*pi)-2*(m*B+n*A)*r**2+8*pi*A*B*r**4)
verify('pole.mass_product_constant',s.limit(value,r,0),m*n/(2*pi))
verify('pole.nonradial_unequal_poles',value.subs({m:3,n:5,A:1,B:2}),15/(2*pi)-22*r**2+16*pi*r**4)

# Independent boundary translation for two non-axial fields with unequal jets.
# Radial quadratic remainders perturb the finite-radius integrals.
f = -3*s.log(r)/(2*pi)+r*(2*s.cos(t)+s.sin(t)) + r**2
g = -5*s.log(r)/(2*pi)+r*(-3*s.cos(t)+4*s.sin(t)) + 2*r**2
rad_f, rad_g = r*s.diff(f,r), r*s.diff(g,r)
ang_f, ang_g = s.diff(f,t), s.diff(g,t)
for label,normal,tangent,expected in [('x',s.cos(t),-s.sin(t),-1),('y',s.sin(t),s.cos(t),-17)]:
    stress = ((rad_f*rad_g-ang_f*ang_g)*normal + (rad_f*ang_g+ang_f*rad_g)*tangent)/r
    integrated = s.integrate(s.expand(stress),(t,-pi,pi))
    verify('pole.translation_'+label+'_limit',s.limit(integrated,r,0),expected)
    checks['pole.translation_'+label+'_positive_radius'] = str(s.simplify(integrated))

p,q,x,y = s.symbols('p q x y',real=True)
# log |1-conj(p+iq)*(x+iy)| as an ordinary real function.
D=(1-p*x-q*y)**2+(q*x-p*y)**2
lift=2*s.log(D)
norm=s.Rational(1,1)-p**2-q**2
robin=-s.log(norm)/(2*pi)
for v,obs in [(p,x),(q,y)]:
    verify('robin.'+str(v),s.diff(robin,v),-s.diff(lift,obs).subs({x:p,y:q})/(4*pi))
verify('robin.nonaxial_derivative',(s.diff(robin,p)*s.Rational(-1,5)+s.diff(robin,q)*s.Rational(1,2)).subs({p:s.Rational(3,10),q:s.Rational(2,5)}),s.Rational(14,75)/pi)

L, b, A0, q0, z=s.symbols('L b A0 q0 z',nonzero=True, real=True)
y0=z/(1+b*z); w=1/(1+b*z)**2; kn=pi*(1/L+b); mode=s.sin(kn*y0)
mu=q0+A0*kn**2
verify('spectral.change_of_variable',s.diff(y0,z),w)
verify('spectral.physical_weighted_equation',-s.diff(A0*mode.diff(z)/w,z)+q0*w*mode,mu*w*mode)
verify('spectral.negative_distortion_example',mu.subs({A0:1,q0:0,b:s.Rational(-1,4),L:2}),pi**2/16)
verify('spectral.positive_distortion_example',mu.subs({A0:1,q0:0,b:1,L:1}),4*pi**2)
print(json.dumps({"method":"Independent symbolic differentiation and integration","sympy":s.__version__,"checked":checks},indent=2))
