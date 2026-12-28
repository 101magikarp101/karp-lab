"""Additional tests after the 199 replay. Run both builds, one job per case."""
from concurrent.futures import ThreadPoolExecutor
from subprocess import check_output
import sys
import time


def arithmetic():
    # Under E=199 the square tests cap 10,11 by 103,110.
    # Use 119 at 12 unless there is a vertex with load 120.
    caps = [0,17,34,51,53,61,71,81,90,96,103,110,119,130,140,150,160,170,180]
    if not all(d*(d-1)-c >= 13*d-143 for d,c in enumerate(caps)):
        raise ValueError('affine bound')
    # Every full 12 sees twelve elevens, preventing 26 full twelves.
    if 26*199-36*143 != 26 or 36-12 >= 26:
        raise ValueError('full twelve count')

    # Alternative: relax the cap on tens to 104. If there is a full
    # twelve, twelve vertices contribute >=0 and all others >=-1.
    # Otherwise a different affine bound suffices.
    caps[10] = 104
    gaps = [d*(d-1)-c-13*d+143 for d,c in enumerate(caps)]
    if not all(3*g >= d-13 for d,g in enumerate(gaps)):
        raise ValueError('relaxed affine bound')
    if 2*199-13*36 <= -26*3 or gaps[11] < 0 or min(gaps) < -1:
        raise ValueError('relaxed count')


def check(case):
    exe, args, prefix = case
    start = time.monotonic()
    output = check_output(['build/'+exe, *map(str,args)], text=True).strip()
    if not output.startswith(prefix):
        raise RuntimeError((exe,args,output))
    print(exe, args, output, round(time.monotonic()-start,2), flush=True)


if __name__ == '__main__':
    arithmetic()
    if sys.argv[1:] == ['--arithmetic']:
        print('PASS conditional arithmetic only')
        sys.exit()
    if len(sys.argv) != 1:
        raise SystemExit('usage: z18_198.py [--arithmetic]')
    cases = []
    for suffix in ('','2'):
        cases.append(('rect'+suffix,(16,10,101),'excluded |'))
        cases.append(('ten'+suffix,(105,0),'105 first 0 excluded supports 0 |'))
        for degree in range(7,12):
            cases.append(('eleven'+suffix,(111,degree),f'111 first {degree} excluded supports '))
    # Run the longest branches first. The 104 test is unnecessary here.
    cases.sort(key=lambda case: {7:0,8:1}.get(case[1][-1],2))
    with ThreadPoolExecutor(max_workers=6) as pool:
        list(pool.map(check,cases))
    print('PASS additional 198 checks (requires z18_199.py)')
