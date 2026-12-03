# Turn ../zerorow2/points.csv into a GP vector  pts=[[d,dir,name,g,x,y],...]
import csv
rows=list(csv.DictReader(open('../zerorow2/points.csv')))
out=[]
for r in rows:
    out.append('[%s,%s,"%s",%s,%s,%s]'%(r['d'],r['direction'],r['name'],r['field'],r['x'],r['y']))
open('points.gp','w').write('pts=['+',\\\n'.join(out)+'];\n')
print(len(rows))
